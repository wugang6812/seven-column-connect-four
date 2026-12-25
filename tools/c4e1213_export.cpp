// Topological Streamed PackTree + Cross-Table Witness Exporter for check12 (C4EB/C4ED) & check13 (C4EF)
// Targets C4W7.Check1213Core:
//   - Stage 2 (C4EB/C4ED): 196-bit stateTree, O(1) reply-30 witnesses (own idxA + Stage-1 B table idxB)
//   - Stage 3 (C4EF): 175-bit stateTree, O(1) reply-14 witnesses (Stage-2 A table idxA + Stage-1 B table idxB)
#include <cstdio>
#include <cstdlib>
#include <cstring>
#include <cstdint>
#include <vector>
#include <string>
#include <algorithm>
#include <unordered_map>
#include <unordered_set>
#include <filesystem>
#include <sstream>
#include <iomanip>
using namespace std;

typedef unsigned __int128 Set;
static vector<uint8_t> D;
static size_t pos = 0;
static void fail(const char* m) { fprintf(stderr, "EXPORT1213 REJECTED at byte %zu: %s\n", pos, m); exit(1); }
static uint8_t rd() { if (pos >= D.size()) fail("stream ends early"); return D[pos++]; }

enum { OPEN = 0, CLOSED = 1, FLIPPED = 2, SEALED = 3 };

struct BitStream {
    vector<uint64_t> w;
    size_t bitLen = 0;
    void push(uint64_t val, int n) {
        if (n <= 0) return;
        if (n < 64) val &= ((1ULL << n) - 1);
        size_t wi = bitLen / 64, bi = bitLen % 64;
        if (wi + 2 > w.size()) w.resize(wi + 2, 0);
        w[wi] |= (val << bi);
        if (bi + n > 64) w[wi + 1] |= (val >> (64 - bi));
        bitLen += n;
    }
    void pushRaw196(const uint64_t s[4]) { push(s[0], 64); push(s[1], 64); push(s[2], 64); push(s[3], 4); }
    void pushRaw175(const uint64_t s[3]) { push(s[0], 64); push(s[1], 64); push(s[2], 47); }
    string toHex() const {
        int top = (int)w.size() - 1;
        while (top > 0 && w[top] == 0) top--;
        if (top < 0 || (top == 0 && w[0] == 0)) return "0";
        ostringstream oss;
        oss << "0x" << hex << w[top];
        for (int i = top - 1; i >= 0; i--) oss << setw(16) << setfill('0') << hex << w[i];
        return oss.str();
    }
};

struct State196 {
    uint64_t w[4];
    bool operator==(const State196& o) const {
        return w[0] == o.w[0] && w[1] == o.w[1] && w[2] == o.w[2] && w[3] == o.w[3];
    }
};
struct State175 {
    uint64_t w[3];
    bool operator==(const State175& o) const { return w[0] == o.w[0] && w[1] == o.w[1] && w[2] == o.w[2]; }
};

static uint64_t readBits(const uint64_t* w, int bitPos, int n) {
    int wi = bitPos / 64, bi = bitPos % 64;
    uint64_t v = w[wi] >> bi;
    if (bi + n > 64) v |= w[wi + 1] << (64 - bi);
    return v & ((1ULL << n) - 1);
}
static void unpack196(const State196& s, uint32_t colB[7], uint8_t h[7], uint8_t f[7], uint8_t m[7]) {
    for (int c = 0; c < 7; c++) colB[c] = (uint32_t)readBits(s.w, 19 * c, 19);
    for (int c = 0; c < 7; c++) {
        uint64_t v = readBits(s.w, 133 + 9 * c, 9);
        h[c] = (uint8_t)(v & 31);
        f[c] = (uint8_t)((v >> 5) & 3);
        m[c] = (uint8_t)((v >> 7) & 3);
    }
}
static State196 pack196Cols(const uint32_t colB[7], const uint8_t h[7], const uint8_t f[7], const uint8_t m[7]) {
    BitStream bs;
    for (int c = 0; c < 7; c++) bs.push(colB[c], 19);
    for (int c = 0; c < 7; c++) bs.push((uint64_t)(h[c] | (f[c] << 5) | (m[c] << 7)), 9);
    while (bs.w.size() < 4) bs.w.push_back(0);
    return State196{{bs.w[0], bs.w[1], bs.w[2], bs.w[3]}};
}
static State196 mirror196(const State196& s) {
    uint32_t cb[7], mcb[7]; uint8_t h[7], f[7], m[7], mh[7], mf[7], mm[7];
    unpack196(s, cb, h, f, m);
    for (int c = 0; c < 7; c++) { mcb[6 - c] = cb[c]; mh[6 - c] = h[c]; mf[6 - c] = f[c]; mm[6 - c] = m[c]; }
    return pack196Cols(mcb, mh, mf, mm);
}
static bool covers196(const State196& sup, const State196& tgt) {
    if (sup == tgt) return true;
    uint32_t sb[7], tb[7]; uint8_t sh[7], sf[7], sm[7], th[7], tf[7], tm[7];
    unpack196(sup, sb, sh, sf, sm);
    unpack196(tgt, tb, th, tf, tm);
    for (int c = 0; c < 7; c++) {
        if (sb[c] != tb[c] || sh[c] != th[c] || sm[c] != tm[c]) return false;
        if (sf[c] != tf[c] && !(sf[c] == SEALED && tf[c] == OPEN)) return false;
    }
    return true;
}
static string hex196(const State196& s) { BitStream bs; bs.pushRaw196(s.w); return bs.toHex(); }
static string hex175(const State175& s) { BitStream bs; bs.pushRaw175(s.w); return bs.toHex(); }

// Loose-key index for O(1) seal-monotonic table lookup
struct LKey {
    uint64_t a, b, c, d;
    bool operator==(const LKey& o) const { return a == o.a && b == o.b && c == o.c && d == o.d; }
};
struct LKH {
    size_t operator()(const LKey& k) const {
        uint64_t x = k.a * 0x9E3779B97F4A7C15ull ^ (k.b + 0x7F4A7C15) * 0xC2B2AE3D27D4EB4Full
                   ^ k.c * 0x165667B19E3779F9ull ^ (k.d + 77) * 0xD6E8FEB86659FD93ull;
        x ^= x >> 29; x *= 0xBF58476D1CE4E5B9ull; return x ^ (x >> 32);
    }
};
static bool lessLKey(const LKey& x, const LKey& y) {
    return x.a != y.a ? x.a < y.a : x.b != y.b ? x.b < y.b : x.c != y.c ? x.c < y.c : x.d < y.d;
}
static LKey looseKey196Dir(const State196& s) {
    uint32_t cb[7]; uint8_t h[7], f[7], m[7];
    unpack196(s, cb, h, f, m);
    LKey k{0, 0, 0, 0};
    for (int i = 0; i < 7; i++) {
        uint64_t v = cb[i];
        if (i < 3) k.a = k.a << 19 | v;
        else if (i < 6) k.b = k.b << 19 | v;
        else k.c = v;
        uint8_t fl = (f[i] == SEALED) ? (uint8_t)OPEN : f[i];
        k.d = k.d << 9 | (uint64_t)(h[i] * 16 + fl * 4 + m[i]);
    }
    return k;
}
static LKey looseKey196(const State196& s) {
    return min(looseKey196Dir(s), looseKey196Dir(mirror196(s)), lessLKey);
}

struct TableEntry { uint16_t tabId; uint32_t idx; State196 s196; };
struct LoadedIndex {
    string modName;
    string importPath; // e.g. "Stage1_Aux11_W0.Data" (multi) or "Test78_SmallC4EC" (single)
    uint32_t numNodes, chunkLog, stateDepth, R, T;
};
struct LooseIndex {
    vector<LoadedIndex> tables;
    unordered_map<LKey, vector<TableEntry>, LKH> map;
    unordered_map<uint64_t, State196> byTabIdx; // key = ((uint64_t)tabId << 32) | idx

    void addEntry(uint16_t tabId, uint32_t idx, const State196& s196) {
        LKey k = looseKey196(s196);
        auto& v = map[k];
        for (const auto& e : v) if (e.s196 == s196) return;
        v.push_back(TableEntry{tabId, idx, s196});
        byTabIdx[((uint64_t)tabId << 32) | idx] = s196;
    }
    void loadFile(const string& path) {
        FILE* f = fopen(path.c_str(), "rb");
        if (!f) { fprintf(stderr, "cannot open index %s\n", path.c_str()); exit(2); }
        char mag[8];
        if (fread(mag, 1, 8, f) != 8) { fprintf(stderr, "bad idx196 magic: %s\n", path.c_str()); exit(2); }
        bool v197 = (memcmp(mag, "C4IDX197", 8) == 0);
        if (!v197 && memcmp(mag, "C4IDX196", 8) != 0) {
            fprintf(stderr, "bad idx196 magic: %s\n", path.c_str()); exit(2);
        }
        uint32_t hdr[7] = {0};
        if (fread(hdr, sizeof(uint32_t), v197 ? 7 : 6, f) != (size_t)(v197 ? 7 : 6)) exit(2);
        string modName(hdr[5], '\0');
        if (hdr[5] > 0 && fread(modName.data(), 1, hdr[5], f) != hdr[5]) exit(2);
        string impPath = modName;
        if (v197) {
            impPath.assign(hdr[6], '\0');
            if (hdr[6] > 0 && fread(impPath.data(), 1, hdr[6], f) != hdr[6]) exit(2);
        }
        uint32_t nEnt = 0;
        if (fread(&nEnt, sizeof(uint32_t), 1, f) != 1) exit(2);
        uint16_t tabId = (uint16_t)tables.size();
        tables.push_back(LoadedIndex{modName, impPath, hdr[0], hdr[1], hdr[2], hdr[3], hdr[4]});
        for (uint32_t i = 0; i < nEnt; i++) {
            uint32_t idx; State196 s196;
            if (fread(&idx, sizeof(uint32_t), 1, f) != 1) exit(2);
            if (fread(s196.w, sizeof(uint64_t), 4, f) != 4) exit(2);
            addEntry(tabId, idx, s196);
        }
        fclose(f);
    }
    bool findCover(const State196& tgt, uint16_t& outTab, uint32_t& outIdx, bool& outMir) const {
        auto it = map.find(looseKey196(tgt));
        if (it == map.end()) return false;
        for (const auto& e : it->second) {
            if (covers196(e.s196, tgt)) { outTab = e.tabId; outIdx = e.idx; outMir = false; return true; }
            if (covers196(mirror196(e.s196), tgt)) { outTab = e.tabId; outIdx = e.idx; outMir = true; return true; }
        }
        return false;
    }
};

static int ceilLog2(size_t n) {
    if (n <= 1) return 0;
    int d = 0; size_t p = 1;
    while (p < n) { p <<= 1; d++; }
    return d;
}
static void emitPTree(FILE* out, const vector<string>& leaves, int depth, size_t idx) {
    size_t span = (size_t)1 << depth;
    if (idx >= leaves.size()) { fputs("PTree.empty", out); return; }
    if (depth == 0) { fprintf(out, "(PTree.leaf (nat_lit %s))", leaves[idx].c_str()); return; }
    size_t mid = idx + (span >> 1);
    fputs("(PTree.node ", out);
    emitPTree(out, leaves, depth - 1, idx);
    fputc(' ', out);
    emitPTree(out, leaves, depth - 1, mid);
    fputc(')', out);
}
static void emitCombine(FILE* out, const char* fn, int depth, size_t pref, int shardD, size_t nLeaves) {
    size_t firstLeaf = pref << depth;
    if (firstLeaf >= nLeaves) { fprintf(out, "%s_empty", fn); return; }
    if (depth == shardD) { fprintf(out, "chk_%zu", pref); return; }
    fprintf(out, "(%s_node ", fn);
    emitCombine(out, fn, depth - 1, pref * 2, shardD, nLeaves);
    fputc(' ', out);
    emitCombine(out, fn, depth - 1, pref * 2 + 1, shardD, nLeaves);
    fputc(')', out);
}

static void emitEmbeddedTable196(FILE* out, const string& defName, const vector<State196>& entries) {
    int cl = 4;
    size_t chunkSz = (size_t)1 << cl;
    size_t nLeaves = (entries.size() + chunkSz - 1) / chunkSz;
    if (nLeaves == 0) nLeaves = 1;
    int depth = ceilLog2(nLeaves);
    vector<string> leaves(nLeaves);
    for (size_t L = 0; L < nLeaves; L++) {
        BitStream bs;
        for (size_t j = 0; j < chunkSz && L * chunkSz + j < entries.size(); j++)
            bs.pushRaw196(entries[L * chunkSz + j].w);
        leaves[L] = bs.toHex();
    }
    fprintf(out, "private noncomputable def %s : StateTable196 := {\n", defName.c_str());
    fprintf(out, "  numNodes := %zu\n  chunkLog := %d\n  stateDepth := %d\n  stateTree := ", entries.size(), cl, depth);
    emitPTree(out, leaves, depth, 0);
    fprintf(out, "\n}\n");
}

// ============================================================================
// PART I: Stage 2 (check12: C4EB / C4ED)
// ============================================================================
namespace S12 {
static const int T = 18, W17 = 18;
static int CAP = 0, LOW = 0, R = 0;
static inline Set cell(int c, int r) { return (Set)1 << (c * W17 + r); }
struct Line { Set s; bool vert, low, upper; };
static vector<Line> LINES;
struct State { Set B, W, X; int h[7], f[7]; bool mix[7]; };
static LKey keyOf(const State& s) {
    LKey k{0, 0, 0, 0}; const Set M = ((Set)1 << W17) - 1;
    for (int i = 0; i < 7; i++) {
        uint64_t v = (uint64_t)((s.B >> (W17 * i)) & M);
        if (i < 3) k.a = k.a << W17 | v; else if (i < 6) k.b = k.b << W17 | v; else k.c = v;
        k.d = k.d << 8 | (uint64_t)(s.h[i] * 8 + s.f[i] * 2 + s.mix[i]);
    }
    return k;
}
static State mirrored(const State& s) {
    const Set M = ((Set)1 << W17) - 1; State t = s; t.B = t.W = t.X = 0;
    for (int c = 0; c < 7; c++) {
        t.X |= ((s.X >> (W17 * c)) & M) << (W17 * (6 - c)); t.mix[6 - c] = s.mix[c];
        t.B |= ((s.B >> (W17 * c)) & M) << (W17 * (6 - c));
        t.W |= ((s.W >> (W17 * c)) & M) << (W17 * (6 - c));
        t.h[6 - c] = s.h[c]; t.f[6 - c] = s.f[c];
    }
    return t;
}
static LKey canonKey(const State& s) { return min(keyOf(s), keyOf(mirrored(s)), lessLKey); }
static State196 pack196(const State& s) {
    uint32_t cb[7]; uint8_t h[7], f[7], m[7]; const Set M = ((Set)1 << W17) - 1;
    for (int c = 0; c < 7; c++) {
        cb[c] = (uint32_t)((s.B >> (W17 * c)) & M);
        h[c] = (uint8_t)s.h[c]; f[c] = (uint8_t)s.f[c]; m[c] = (uint8_t)(s.mix[c] ? 1 : 0);
    }
    return pack196Cols(cb, h, f, m);
}
static bool realFour(Set x) { for (auto& l : LINES) if ((x & l.s) == l.s) return true; return false; }
static bool can(Set P, Set V, Set C) { for (auto& l : LINES) { Set t = l.vert ? V : P; if ((t & l.s) == l.s && (l.vert || (C & l.s) != l.s)) return true; } return false; }
static bool flat(Set P, Set C) { for (auto& l : LINES) if (!l.vert && (P & l.s) == l.s && (C & l.s) != l.s) return true; return false; }
static bool inBlock(const State& s, int c) { return s.f[c] == OPEN && (s.h[c] == R || (s.h[c] == R + 1 && ((s.B | s.X) & cell(c, R)))); }
static bool answered(const State& s, int c) { return s.f[c] != OPEN || s.h[c] >= CAP || inBlock(s, c); }
static bool live(const State& s, int c) { return (s.f[c] == OPEN || s.f[c] == SEALED) && s.h[c] < T; }
static bool oddCol(const State& s, int c) { return s.h[c] % 2 == 1; }
static Set above(const State& s, int c, int step, int top) { Set p = 0; for (int r = s.h[c]; r < top; r += step) p |= cell(c, r); return p; }
static Set rowsFrom(int a, int b) { Set p = 0; for (int c = 0; c < 7; c++) for (int r = max(a, 0); r < min(b, T); r++) p |= cell(c, r); return p; }
static Set completes(Set black) { Set z = 0; for (auto& l : LINES) { Set m = l.s & ~black; if (m && (m & (m - 1)) == 0) z |= m; } return z; }

struct Cells { Set all, low, now; };
static Cells blackCells(const State& s) {
    Set occ = s.B | s.W | s.X, x = 0; Cells k; bool any = false;
    for (int c = 0; c < 7; c++) if (s.mix[c]) { any = true; for (int r = R; r < R + 4; r++) x |= cell(c, r); }
    const Set lower = rowsFrom(0, R + 4), blk = rowsFrom(R, R + 4);
    Set second = 0, third = 0, passed = 0, mid = 0;
    for (int c = 0; c < 7; c++) {
        if (s.h[c] >= R + 5) { for (int r = R; r < R + 4; r++) passed |= cell(c, r); if (s.mix[c]) third |= cell(c, R + 2); }
        if (s.mix[c]) second |= cell(c, R + 1);
    }
    k.all = k.now = completes(s.B);
    k.low = completes((s.B & lower) | second) & lower;
    if (any) {
        for (int c = 0; c < 7; c++) if (s.mix[c]) mid |= completes((s.B & passed) | cell(c, R + 2)) & blk;
        Set up = completes((s.B & rowsFrom(R + 1, T)) | third);
        k.now |= k.low | (up & ~blk);
        k.all |= k.low | mid | up;
    }
    occ |= x; Set high = rowsFrom(LOW, T); occ |= high;
    k.all &= ~occ; k.low &= ~occ; k.now &= ~occ;
    return k;
}

struct CellWit { uint8_t src, dir, off; };
static bool findDirOff(Set M, int c, int r, uint8_t& outDir, uint8_t& outOff) {
    static const int DC[4] = {0, 1, 1, 1}, DR[4] = {1, 0, 1, -1};
    for (int dir = 0; dir < 4; dir++) for (int off = 0; off < 4; off++) {
        int c0 = c - off * DC[dir], r0 = r - off * DR[dir];
        int c3 = c0 + 3 * DC[dir], r3 = r0 + 3 * DR[dir];
        if (c0 < 0 || c3 >= 7 || r0 < 0 || r0 >= T || r3 < 0 || r3 >= T) continue;
        bool ok = true;
        for (int k = 0; k < 4; k++) if (k != off && !(M & cell(c0 + k * DC[dir], r0 + k * DR[dir]))) { ok = false; break; }
        if (ok) { outDir = (uint8_t)dir; outOff = (uint8_t)off; return true; }
    }
    return false;
}
static CellWit extractCellWit(const State& s, int c, int r, bool needNow) {
    if (realFour(s.B | cell(c, r))) return CellWit{0, 0, 0};
    const Set lower = rowsFrom(0, R + 4);
    Set second = 0, third = 0, passed = 0; bool any = false;
    for (int cc = 0; cc < 7; cc++) {
        if (s.mix[cc]) { any = true; second |= cell(cc, R + 1); }
        if (s.h[cc] >= R + 5) { for (int rr = R; rr < R + 4; rr++) passed |= cell(cc, rr); if (s.mix[cc]) third |= cell(cc, R + 2); }
    }
    uint8_t dir = 0, off = 0;
    if (r < R + 4 && findDirOff((s.B & lower) | second, c, r, dir, off)) return CellWit{1, dir, off};
    if (any && (!needNow || r < R || r >= R + 4) && findDirOff((s.B & rowsFrom(R + 1, T)) | third, c, r, dir, off))
        return CellWit{2, dir, off};
    if (!needNow && any && r >= R && r < R + 4) {
        for (int mc = 0; mc < 7; mc++) if (s.mix[mc])
            if (findDirOff((s.B & passed) | cell(mc, R + 2), c, r, dir, off)) return CellWit{(uint8_t)(3 + mc), dir, off};
    }
    fail("S12 cannot extract CellWit"); return CellWit{0, 0, 0};
}

static int poison(const State& s, Set bc, int c) { if (!live(s, c)) return 99; for (int y = s.h[c] + 1; y < T; y += 2) if (bc & cell(c, y)) return y; return 99; }
static Set own(const State& s, const Cells& k, int c, bool final) {
    if (s.f[c] == CLOSED) { Set p = 0; for (int r = s.h[c]; r < T; r++) if (r % 2) p |= cell(c, r); return p; }
    if (s.f[c] == FLIPPED) return above(s, c, 1, T);
    int any = poison(s, k.all, c), low = any < R + 4 ? poison(s, k.low, c) : any;
    Set p = above(s, c, 2, min(low, min(R + 4, T)));
    if (any >= R + 4 && !(inBlock(s, c) && !final)) p |= above(s, c, 2, min(any, T));
    if (s.mix[c]) p |= above(s, c, 1, R + 4);
    return p;
}
static Set nextCell(const State& s, int c) { return s.h[c] < T && !(s.mix[c] && s.h[c] < R + 4) ? cell(c, s.h[c]) : 0; }
static Set coveredCells(const State& s) {
    Set k = 0;
    for (int c = 0; c < 7; c++) for (int r = 0; r < T; r++)
        if (r > s.h[c] || (r > 0 && (s.B & cell(c, r - 1))) || (s.mix[c] && r > R && r < R + 4)) k |= cell(c, r);
    return k;
}
static bool canLeave(const State& s, Set bc, int c, int& target) {
    if (!inBlock(s, c)) return false;
    int h = s.h[c]; target = (h == R) ? R + 4 : R + 5;
    for (int y = h + 1; y < target; y += 2) if (bc & cell(c, y)) return false;
    return true;
}
static Set UP = 0, RowR[7];
static size_t gPlanUpReject = 0;
static bool canUp(Set P, Set E, Set C) {
    if (!E) return false;
    const Set Pu = P | E, Cu = C | E;
    for (auto& l : LINES)
        if (!l.vert && l.upper && (l.s & E) != 0 && (Pu & l.s) == l.s && (Cu & l.s) != l.s) return true;
    return false;
}
static bool tempo(unsigned both, unsigned bo, Set P0, Set V0, const Set* U, Set C) {
    for (int w = 0; w < 7; w++) if (both >> w & 1) {
        unsigned rest = both & ~(1u << w); bool ok = false;
        if (can(P0, V0, C)) return false;
        if (canUp(P0, UP, C)) return false;
        for (int f = 0; f < 7 && !ok; f++) if ((rest | bo) >> f & 1) {
            Set Q = P0 | U[f];
            const Set sv = UP;
            UP |= RowR[f];
            if (!flat(Q, C) && !canUp(Q, UP, C) && tempo(rest & ~(1u << f), bo & ~(1u << f), Q, V0, U, C)) ok = true;
            UP = sv;
        }
        if (!ok) return false;
    }
    return true;
}
struct PlanWit { uint8_t mode, m, y; CellWit cw; };
static bool findPlanWit(const State& s, const Cells& k, PlanWit& out) {
    const Set bc = k.all; UP = 0; for (int c = 0; c < 7; c++) RowR[c] = 0;
    Set ow[7], U[7]; unsigned odd = 0, frz = 0;
    for (int c = 0; c < 7; c++) {
        ow[c] = own(s, k, c, true); U[c] = above(s, c, 1, T);
        if (live(s, c) && oddCol(s, c)) { odd |= 1u << c; if (poison(s, bc, c) < 99) frz |= 1u << c; }
    }
    Set P = s.W | s.X, V = s.W, C = coveredCells(s);
    for (int c = 0; c < 7; c++) { P |= ow[c]; V |= ow[c] & nextCell(s, c); }
    if (frz && !can(P, V, C)) {
        for (int m = 0; m < 7; m++) if (frz >> m & 1)
            if (tempo(odd & ~frz, frz & ~(1u << m), P, V, U, C)) { out = PlanWit{0, (uint8_t)m, 0, CellWit{0, 0, 0}}; return true; }
    }
    for (int m = 0; m < 7; m++) if (!answered(s, m) && s.h[m] % 2 == 0) {
        int h = s.h[m], y = -1;
        for (int r = h + 2; r < T; r += 2) if ((bc & cell(m, r)) && !(r >= R && r < R + 4)) { y = r; break; }
        if (y < 0 || poison(s, bc, m) < y) continue;
        Set Q = s.W | s.X, VV = s.W, mine = cell(m, y - 1), Um = 0;
        for (int r = h; r <= y - 2; r += 2) mine |= cell(m, r);
        for (int r = h; r < y; r++) Um |= cell(m, r);
        for (int c = 0; c < 7; c++) if (c != m) { Q |= ow[c]; VV |= ow[c] & nextCell(s, c); }
        Q |= mine; VV |= mine & (cell(m, h) | cell(m, h + 1));
        Set C2 = C & ~cell(m, y - 1);
        if (can(Q, VV, C2)) continue;
        Set U2[7]; memcpy(U2, U, sizeof U); U2[m] = Um;
        UP = 0;
        for (int c = 0; c < 7; c++) {
            RowR[c] = (y == R + 4 && c != m && s.h[c] == R + 1 && (s.B & cell(c, R))) ? cell(c, R) : (Set)0;
            if (s.f[c] == FLIPPED) UP |= RowR[c];
        }
        if (canUp(Q, UP, C2)) { gPlanUpReject++; continue; }
        if (tempo((odd & ~frz) | (1u << m), frz, Q, VV, U2, C2)) {
            out = PlanWit{1, (uint8_t)m, (uint8_t)y, extractCellWit(s, m, y, true)};
            return true;
        } else if (y == R + 4) {
            Set svUP = UP, svRow[7]; memcpy(svRow, RowR, sizeof RowR);
            UP = 0; memset(RowR, 0, sizeof RowR);
            if (tempo((odd & ~frz) | (1u << m), frz, Q, VV, U2, C2)) gPlanUpReject++;
            UP = svUP; memcpy(RowR, svRow, sizeof RowR);
        }
    }
    return false;
}
static void drop(State& s, int c, int who) { if (s.h[c] >= T) fail("col overflow"); (who ? s.W : s.B) |= cell(c, s.h[c]); s.h[c]++; }
static void climb(State& t, int c, int last) {
    int h = t.h[c];
    for (int r = h; r <= last; r++) {
        if (t.mix[c] && r < R + 4) { t.X |= cell(c, r); t.h[c]++; }
        else drop(t, c, (r - h) % 2 ? 0 : 1);
    }
}
static bool lowered(const State& s, State& t) {
    if (s.f[3] != OPEN || s.h[3] != R + 7) return false;
    t = s; const int A = R + 4;
    auto who = [&](int c, int r) { return r >= s.h[c] ? 0 : (s.B & cell(c, r)) ? 1 : (s.W & cell(c, r)) ? 2 : 3; };
    for (int c = 0; c < 7; c++) if (c != 3) {
        const int h = s.h[c]; const bool onBlack = h > R && ((s.B | s.X) & cell(c, R));
        if (s.f[c] != CLOSED && h <= R + 1) continue;
        if (h < A + 2) return false;
        if (who(c, A) != (onBlack ? 1 : 2) || who(c, A + 1) != (onBlack ? 2 : 1)) return false;
        for (int r = A; r < T; r++) t.B &= ~cell(c, r), t.W &= ~cell(c, r);
        if (s.f[c] == CLOSED) {
            t.h[c] = max(h - 2, CAP);
            for (int r = A; r < t.h[c]; r++) { int x = r + 2 < h ? who(c, r + 2) : (r % 2 ? 2 : 1); (x == 1 ? t.B : t.W) |= cell(c, r); }
            continue;
        }
        if (onBlack && who(c, A + 2) != 1) return false;
        t.h[c] = h - 2;
        if (h - 2 == A + (onBlack ? 1 : 0)) {
            t.h[c] = onBlack ? R + 1 : R;
            for (int r = t.h[c]; r < A; r++) t.B &= ~cell(c, r), t.W &= ~cell(c, r), t.X &= ~cell(c, r);
        } else for (int r = A; r < h - 2; r++) (who(c, r + 2) == 1 ? t.B : t.W) |= cell(c, r);
        if (h >= CAP && s.f[c] == OPEN) t.f[c] = SEALED;
    }
    return true;
}
static void checkXInvariant(const State& s) {
    for (int c = 0; c < 7; c++) {
        Set expX = 0, occ = 0;
        for (int r = 0; r < s.h[c]; r++) occ |= cell(c, r);
        if (s.mix[c]) { if (s.h[c] <= R) fail("S12 X inv"); for (int r = R; r < min(s.h[c], R + 4); r++) expX |= cell(c, r); }
        Set colM = (((Set)1 << W17) - 1) << (W17 * c);
        if ((s.X & colM) != expX || (s.B & expX) || (s.W & expX) || ((s.B | s.W | s.X) & colM) != occ) fail("S12 X inv violated");
    }
}

struct PoisonColWit { uint8_t pyAll; CellWit witAll; uint8_t pyLow, srcL, dirL, offL; };
struct RawChildRef { LKey canon; State196 s196; };
struct RawAction {
    int c;
    uint8_t r; // 0..20, 30=pair(250), 31=imm
    uint8_t seal, immCol;
    CellWit immWit;
    State196 low196; // for r==30
    vector<RawChildRef> children;
};
struct RawNode {
    State s; State196 s196;
    uint8_t tag; bool sym, hasPy, hasExtPy;
    PoisonColWit pw[7];
    uint8_t c1, c2; CellWit dw1, dw2;
    PlanWit planW;
    vector<RawAction> actions;
};
static unordered_map<LKey, uint32_t, LKH> rawMap;
static vector<RawNode> rawNodes;

static void fillPoisons(const State& s, const Cells& k, bool includeOpen, RawNode& rn) {
    rn.hasPy = false; rn.hasExtPy = false;
    Set lower = rowsFrom(0, R + 4), bLower = s.B & lower, second = 0;
    for (int cc = 0; cc < 7; cc++) if (s.mix[cc]) second |= cell(cc, R + 1);
    Set bLowFull = bLower | second;
    for (int c = 0; c < 7; c++) {
        rn.pw[c] = PoisonColWit{0, CellWit{0, 0, 0}, 0, 0, 0, 0};
        if (!includeOpen && !answered(s, c)) continue;
        int pa = poison(s, k.all, c);
        if (pa >= 99) continue;
        rn.hasPy = true; rn.pw[c].pyAll = (uint8_t)pa;
        rn.pw[c].witAll = extractCellWit(s, c, pa, false);
        if (rn.pw[c].witAll.src != 0) rn.hasExtPy = true;
        if (pa < R + 4) {
            if (rn.pw[c].witAll.src == 1) rn.pw[c].pyLow = (uint8_t)pa;
            else {
                int pl = poison(s, k.low, c);
                if (pl < 99) {
                    rn.pw[c].pyLow = (uint8_t)pl;
                    if (realFour(bLower | cell(c, pl))) rn.pw[c].srcL = 0;
                    else { rn.pw[c].srcL = 1; if (!findDirOff(bLowFull, c, pl, rn.pw[c].dirL, rn.pw[c].offL)) fail("S12 low wit"); }
                    if (pl != pa || rn.pw[c].srcL != 0) rn.hasExtPy = true;
                } else { rn.pw[c].pyLow = 0; rn.hasExtPy = true; }
            }
        } else rn.pw[c].pyLow = (uint8_t)pa;
    }
}

static void checkStateValid(const State& s, Cells& k, int thrCols[7], int& thr) {
    checkXInvariant(s);
    for (int c = 0; c < 7; c++) {
        if (s.f[c] == FLIPPED && s.h[c] % 2 == 0) fail("flip even");
        if (s.f[c] == CLOSED && s.h[c] < CAP) fail("closed < CAP");
        if (s.h[c] > CAP + 1) fail("col too high");
        if (s.f[c] == OPEN && s.h[c] > R + 1 && s.h[c] <= R + 4) fail("inside block");
        if (s.f[c] == OPEN && s.h[c] == R + 1 && !((s.B | s.X) & cell(c, R))) fail("White at block start");
    }
    k = blackCells(s);
    Set bc = k.all, WP = s.W | s.X, WV = s.W, CV = coveredCells(s);
    for (int c = 0; c < 7; c++) if (answered(s, c)) { Set o = own(s, k, c, false); WP |= o; WV |= o & nextCell(s, c); }
    if (realFour(s.B)) fail("black already has four");
    if (can(WP, WV, CV)) fail("white wins in answered");
    thr = 0;
    for (int c = 0; c < 7; c++) {
        int g;
        if (!answered(s, c)) {
            Set x = cell(c, s.h[c]);
            if (can(WP | x, WV | x, CV)) fail("white wins at once");
            if (k.now & x) thrCols[thr++] = c;
        } else if (canLeave(s, bc, c, g)) {
            if (can(WP | cell(c, g), WV, CV)) fail("white wins leaving block");
        }
    }
}

static RawAction parseReplyAction(const State& s, int c, int kind, int target, vector<State>& nextStates) {
    State t = s; int fresh = -1;
    if (kind == 0) { drop(t, c, 1); if (t.h[c] == R || t.h[c] == CAP) fresh = c; }
    else if (kind == 1) { if (t.h[c] < CAP) climb(t, c, CAP - 1); t.f[c] = CLOSED; }
    else { climb(t, c, target); if (t.h[c] == CAP) fresh = c; }
    checkXInvariant(t);
    bool open[7]; Set b2 = blackCells(t).now; int immCol = -1;
    for (int d = 0; d < 7; d++) {
        open[d] = t.f[d] == OPEN && (t.h[d] < CAP || d == fresh) && (!inBlock(t, d) || d == fresh);
        if (open[d] && (b2 & cell(d, t.h[d]))) { if (immCol < 0) immCol = d; }
    }
    if (realFour(t.B)) fail("black four in block");
    RawAction ra; ra.c = c; ra.seal = 0; ra.immCol = 0;
    if (immCol >= 0) {
        ra.r = 31; ra.immCol = (uint8_t)immCol; ra.immWit = extractCellWit(t, immCol, t.h[immCol], true);
        return ra;
    }
    int r = rd(), m = rd();
    if (r == 250) {
        State low;
        if (kind != 0 || c != 3 || m != 0 || !lowered(s, low)) fail("centre pair does not fit");
        checkXInvariant(low);
        ra.r = 30; ra.seal = 0; ra.low196 = pack196(low);
        if (!(keyOf(low) == keyOf(s))) nextStates.push_back(low);
        return ra;
    }
    ra.r = (uint8_t)r; ra.seal = (uint8_t)m;
    int late = -1;
    if (r < 7) { if (!open[r]) fail("reply not open"); drop(t, r, 0); }
    else if (r < 14) {
        int d = r - 7;
        if (open[d] || !live(t, d) || !oddCol(t, d) || !(t.f[d] == SEALED || (t.f[d] == OPEN && t.h[d] >= CAP) || inBlock(t, d))) fail("illegal tempo");
        t.f[d] = FLIPPED;
    } else if (r < 21) {
        int d = r - 14;
        if (open[d] || !inBlock(t, d) || t.h[d] != R || t.mix[d]) fail("illegal late entry");
        late = d;
    } else fail("bad reply code");
    for (int d = 0; d < 7; d++) if (m >> d & 1) { if (t.f[d] != OPEN) fail("seal twice"); t.f[d] = SEALED; }
    auto addBranch = [&](const State& p) {
        checkXInvariant(p);
        ra.children.push_back(RawChildRef{canonKey(p), pack196(p)});
        nextStates.push_back(p);
    };
    if (late < 0) { addBranch(t); return ra; }
    State p = t; drop(p, late, 0); if (!realFour(p.B)) addBranch(p);
    p = t; climb(p, late, R + 3); drop(p, late, 0); if (!realFour(p.B)) addBranch(p);
    p = t; p.X |= cell(late, R); p.h[late]++; p.mix[late] = true;
    addBranch(p);
    return ra;
}

static uint32_t parseVisit(const State& s) {
    LKey ck = canonKey(s);
    auto it = rawMap.find(ck);
    if (it != rawMap.end()) return it->second;
    uint32_t myRaw = (uint32_t)rawNodes.size();
    rawMap[ck] = myRaw;
    rawNodes.push_back(RawNode{});
    rawNodes[myRaw].s = s; rawNodes[myRaw].s196 = pack196(s);

    Cells k; int thrCols[7], thr = 0;
    checkStateValid(s, k, thrCols, thr);
    Set bc = k.all;

    uint8_t tag = rd();
    if (tag == 'L') {
        if (thr >= 2) {
            rawNodes[myRaw].tag = 0; rawNodes[myRaw].sym = false;
            fillPoisons(s, k, false, rawNodes[myRaw]);
            rawNodes[myRaw].c1 = (uint8_t)thrCols[0]; rawNodes[myRaw].c2 = (uint8_t)thrCols[1];
            rawNodes[myRaw].dw1 = extractCellWit(s, thrCols[0], s.h[thrCols[0]], true);
            rawNodes[myRaw].dw2 = extractCellWit(s, thrCols[1], s.h[thrCols[1]], true);
            return myRaw;
        }
        PlanWit pw;
        if (!findPlanWit(s, k, pw)) fail("leaf not justified");
        rawNodes[myRaw].tag = 1; rawNodes[myRaw].sym = false;
        fillPoisons(s, k, true, rawNodes[myRaw]);
        rawNodes[myRaw].planW = pw;
        return myRaw;
    }
    if (tag != 'N') fail("bad tag");
    rawNodes[myRaw].tag = 2;
    bool sym = (keyOf(s) == keyOf(mirrored(s)));
    rawNodes[myRaw].sym = sym;
    fillPoisons(s, k, false, rawNodes[myRaw]);

    int acts = 0; vector<State> nextStates; vector<RawAction> actsVec;
    for (int a = 0; a < 21; a++) {
        int c = a % 7, kind = a / 7, target = 0; bool legal;
        if (kind == 0) legal = !answered(s, c);
        else if (kind == 1) legal = (s.f[c] == SEALED || (s.f[c] == OPEN && s.h[c] >= CAP)) && oddCol(s, c) && poison(s, bc, c) == 99;
        else legal = canLeave(s, bc, c, target);
        if (!legal) continue;
        acts++;
        if (sym && c > 3) continue;
        actsVec.push_back(parseReplyAction(s, c, kind, target, nextStates));
    }
    if (!acts) fail("no legal acts");
    sort(actsVec.begin(), actsVec.end(), [](const RawAction& x, const RawAction& y) { return x.c < y.c; });
    rawNodes[myRaw].actions = std::move(actsVec);
    for (const State& nt : nextStates) parseVisit(nt);
    return myRaw;
}

struct FinalChild { bool mir; uint32_t childIdx; };
struct FinalAction {
    uint8_t r, seal, immCol;
    CellWit immWit;
    State196 low196;
    // resolved after topoDfs for r==30:
    bool mirA, mirB;
    uint32_t idxA, idxB;
    uint16_t tabB;
    vector<FinalChild> children;
};
struct FinalNode {
    State s; State196 s196;
    uint8_t tag; bool sym, hasPy, hasExtPy;
    PoisonColWit pw[7];
    uint8_t c1, c2; CellWit dw1, dw2;
    PlanWit planW;
    vector<FinalAction> actions;
};
static vector<int> rawMark;
static vector<uint32_t> rawToTopo;
static vector<FinalNode> topoNodes;

// Iterative post-order DFS for non-250 edges (stack-safe on 3.6M+ nodes)
static uint32_t topoDfs(uint32_t rootU) {
    if (rawMark[rootU] == 2) return rawToTopo[rootU];
    struct Frame { uint32_t u; size_t actIdx; size_t chIdx; };
    vector<Frame> st;
    rawMark[rootU] = 1;
    st.push_back({rootU, 0, 0});
    while (!st.empty()) {
        auto& fr = st.back();
        const RawNode& rn = rawNodes[fr.u];
        if (rn.tag == 2 && fr.actIdx < rn.actions.size()) {
            const auto& act = rn.actions[fr.actIdx];
            if (act.r < 21 && fr.chIdx < act.children.size()) {
                uint32_t vRaw = rawMap.at(act.children[fr.chIdx++].canon);
                if (rawMark[vRaw] == 0) {
                    rawMark[vRaw] = 1;
                    st.push_back({vRaw, 0, 0});
                } else if (rawMark[vRaw] == 1) {
                    fprintf(stderr, "CYCLE DETECTED in non-250 check12 DAG!\n"); exit(1);
                }
                continue;
            }
            fr.actIdx++; fr.chIdx = 0;
            continue;
        }
        uint32_t u = fr.u;
        st.pop_back();
        FinalNode fn;
        fn.s = rn.s; fn.s196 = rn.s196; fn.tag = rn.tag; fn.sym = rn.sym;
        fn.hasPy = rn.hasPy; fn.hasExtPy = rn.hasExtPy;
        memcpy(fn.pw, rn.pw, sizeof fn.pw);
        fn.c1 = rn.c1; fn.c2 = rn.c2; fn.dw1 = rn.dw1; fn.dw2 = rn.dw2; fn.planW = rn.planW;
        if (rn.tag == 2) {
            for (const auto& act : rn.actions) {
                FinalAction fa{act.r, act.seal, act.immCol, act.immWit, act.low196, false, false, 0, 0, 0, {}};
                if (act.r < 21) {
                    for (const auto& ch : act.children) {
                        uint32_t vRaw = rawMap.at(ch.canon);
                        uint32_t vTopo = rawToTopo[vRaw];
                        bool mir = false;
                        if (!(topoNodes[vTopo].s196 == ch.s196)) {
                            if (!(pack196(mirrored(rawNodes[vRaw].s)) == ch.s196)) fail("S12 child196 mismatch");
                            mir = true;
                        }
                        fa.children.push_back(FinalChild{mir, vTopo});
                    }
                }
                fn.actions.push_back(std::move(fa));
            }
        }
        uint32_t myTopo = (uint32_t)topoNodes.size();
        for (const auto& fa : fn.actions)
            for (const auto& ch : fa.children)
                if (ch.childIdx >= myTopo) fail("S12 topo order violated");
        topoNodes.push_back(std::move(fn));
        rawToTopo[u] = myTopo;
        rawMark[u] = 2;
    }
    return rawToTopo[rootU];
}

static void pushCellWit(BitStream& pbs, const CellWit& cw, bool needNow) {
    pbs.push(cw.src, needNow ? 2 : 4);
    if (cw.src != 0) { pbs.push(cw.dir, 2); pbs.push(cw.off, 2); }
}
static void pushAction(BitStream& pbs, const FinalAction& fa, const vector<int>& tabBRemap) {
    pbs.push(fa.r, 5);
    if (fa.r == 31) {
        pbs.push(fa.immCol, 3); pushCellWit(pbs, fa.immWit, true);
    } else if (fa.r == 30) {
        pbs.push(fa.mirA ? 1 : 0, 1);
        pbs.push(fa.idxA, 26);
        pbs.push(tabBRemap[fa.tabB], 4);
        pbs.push(fa.mirB ? 1 : 0, 1);
        pbs.push(fa.idxB, 26);
    } else {
        pbs.push(fa.seal, 7);
        for (const auto& ch : fa.children) {
            pbs.push(ch.mir ? 1 : 0, 1);
            pbs.push(ch.childIdx, 26);
        }
    }
}

static int run(int kind, const char* inPath, const string& outDir, const string& modName,
               int chunkLog, int shardD, int maxWorkers, const string& saveIdx, bool dryRun,
               bool embedOthers, const unordered_set<string>& importMods, const LooseIndex& idxB) {
    int cap[7]; for (int c = 0; c < 7; c++) cap[c] = rd();
    int hx = 0, n0 = 0, so = 0; if (kind == 'B') { hx = rd(); n0 = rd(); so = rd(); }
    int fi = rd(); R = rd(); CAP = cap[0]; LOW = CAP + 2;
    for (int c = 0; c < 7; c++) if (cap[c] != CAP) fail("caps");
    if (hx || n0 || so || fi != CAP) fail("mode");
    if (CAP % 2 || CAP > 14 || R % 2 || R < 2 || R + 4 >= CAP) fail("block");

    for (int c = 0; c < 7; c++) for (int r = 0; r < T; r++) for (int k = 0; k < 4; k++) {
        int dc = k ? 1 : 0, dr = k == 0 ? 1 : k == 1 ? 0 : k == 2 ? 1 : -1;
        int ec = c + 3 * dc, er = r + 3 * dr;
        if (ec > 6 || er < 0 || er >= T) continue;
        Line l; l.s = 0; l.vert = (k == 0); l.low = max(r, er) < R + 4; l.upper = min(r, er) >= R;
        for (int i = 0; i < 4; i++) l.s |= cell(c + i * dc, r + i * dr);
        LINES.push_back(l);
    }

    rawMap.reserve(1 << 20);
    bool hasOnlyRoot = false; State onlyRootState{}; int onlyWm = 255; RawAction onlyRootAct{};
    vector<pair<State196, uint32_t>> rootRefs;

    if (kind == 'B') {
        State s; memset(&s, 0, sizeof s);
        int n = rd();
        for (int i = 0; i < n; i++) {
            int c = rd(); if (c > 6) fail("history");
            drop(s, c, i % 2);
            if (realFour(s.B) || realFour(s.W)) fail("game over in history");
        }
        for (int c = 0; c < 7; c++)
            for (int r = R; r < min(s.h[c], R + 4); r++)
                if (((s.B & cell(c, r)) != 0) != ((r - R) % 2 == ((s.B & cell(c, R)) ? 0 : 1)))
                    fail("history block pattern");
        int tr0 = rd(), wm = rd(), b = rd();
        if (tr0) fail("tower");
        if (b != 255 && wm != 255) fail("both b and wm");
        if (b == 255) { if (n % 2 == 0) fail("White must move"); }
        else { if (n % 2) fail("Black must move"); if (b > 6 || (s.h[b] >= R && s.h[b] <= R + 4) || s.h[b] >= CAP) fail("first move"); drop(s, b, 0); }
        if (wm != 255) {
            if (wm >= 7) fail("expected wm < 7");
            Cells k; int thrCols[7], thr = 0;
            checkStateValid(s, k, thrCols, thr);
            if (answered(s, wm)) fail("wm not open");
            hasOnlyRoot = true; onlyRootState = s; onlyWm = wm;
            vector<State> nextStates;
            onlyRootAct = parseReplyAction(s, wm, 0, 0, nextStates);
            for (const State& nt : nextStates) parseVisit(nt);
        } else {
            uint32_t ridx = parseVisit(s);
            rootRefs.push_back({pack196(s), ridx});
        }
    }
    while (rd()) {
        State x; memset(&x, 0, sizeof x);
        for (int c = 0; c < 7; c++) {
            int hh = rd(), lo = rd(), hi = rd(), fl = rd(), mi = rd(), m = lo | (hi << 8);
            if (hh > CAP + 1 || fl > 3 || mi > 1) fail("extra pos");
            x.h[c] = hh; x.f[c] = fl; x.mix[c] = (mi != 0);
            for (int r = 0; r < hh; r++) {
                if (mi && r >= R && r < R + 4) x.X |= cell(c, r);
                else if (m >> r & 1) x.B |= cell(c, r);
                else x.W |= cell(c, r);
            }
            if (mi && hh <= R) fail("extra pos mix");
            if (hh > R + 1 && !mi)
                for (int r = R; r < min(hh, R + 4); r++)
                    if (((x.B & cell(c, r)) != 0) != ((r - R) % 2 == ((x.B & cell(c, R)) ? 0 : 1)))
                        fail("extra pos pattern");
        }
        if (realFour(x.B) || realFour(x.W)) fail("extra pos over");
        uint32_t ridx = parseVisit(x);
        rootRefs.push_back({pack196(x), ridx});
    }
    if (pos != D.size()) fail("extra bytes");

    rawMark.assign(rawNodes.size(), 0);
    rawToTopo.assign(rawNodes.size(), 0);
    topoNodes.reserve(rawNodes.size());
    for (uint32_t u = 0; u < rawNodes.size(); u++) topoDfs(u);

    size_t N = topoNodes.size();
    size_t chunkSz = (size_t)1 << chunkLog;
    size_t nLeaves = (N + chunkSz - 1) / chunkSz;
    int sDepth = ceilLog2(nLeaves);
    if (shardD > sDepth) shardD = sDepth;

    // Build own loose index over ALL topoNodes & collect eligible Stage-2 A-table entries
    LooseIndex ownIdx;
    vector<pair<uint32_t, State196>> aEntries;
    for (uint32_t i = 0; i < N; i++) {
        ownIdx.addEntry(0, i, topoNodes[i].s196);
        const State& st = topoNodes[i].s;
        if (st.h[3] == R + 7 && (st.f[3] == OPEN || st.f[3] == SEALED))
            aEntries.push_back({i, topoNodes[i].s196});
    }

    // Resolve every r==30 centre-pair witness against ownIdx (A) AND idxB (Stage-1 B)!
    vector<size_t> bUseCount(idxB.tables.size(), 0);
    size_t nPair = 0;
    for (auto& fn : topoNodes) {
        if (fn.tag != 2) continue;
        for (auto& fa : fn.actions) {
            if (fa.r != 30) continue;
            nPair++;
            uint16_t dummyA = 0;
            if (!ownIdx.findCover(fa.low196, dummyA, fa.idxA, fa.mirA))
                fail("r==250 lowered state NOT covered in own Stage-2 DAG (A)!");
            if (!idxB.findCover(fa.low196, fa.tabB, fa.idxB, fa.mirB))
                fail("r==250 lowered state NOT covered in Stage-1 B tables!");
            bUseCount[fa.tabB]++;
        }
    }

    // Compact list of actually-used Stage-1 B tables (with optional local embedding for uncompiled test deps)
    vector<int> tabBRemap(idxB.tables.size(), -1);
    vector<uint16_t> usedBTabs;
    vector<uint16_t> importedBTabs;
    vector<State196> embeddedBEntries;
    unordered_map<uint64_t, uint32_t> embeddedBPos;
    int embeddedBTabSlot = -1;
    for (size_t t = 0; t < idxB.tables.size(); t++) {
        if (bUseCount[t] == 0) continue;
        if (embedOthers && !importMods.count(idxB.tables[t].modName)) {
            if (embeddedBTabSlot < 0) embeddedBTabSlot = (int)importedBTabs.size();
            tabBRemap[t] = -2; // sentinel for embedded table
        } else {
            tabBRemap[t] = (int)importedBTabs.size();
            importedBTabs.push_back((uint16_t)t);
        }
        usedBTabs.push_back((uint16_t)t);
    }
    if (embeddedBTabSlot >= 0) {
        embeddedBTabSlot = (int)importedBTabs.size();
        for (auto& fn : topoNodes) {
            if (fn.tag != 2) continue;
            for (auto& fa : fn.actions) {
                if (fa.r != 30) continue;
                if (tabBRemap[fa.tabB] == -2) {
                    uint64_t key = ((uint64_t)fa.tabB << 32) | fa.idxB;
                    auto it = embeddedBPos.find(key);
                    uint32_t newIdx;
                    if (it == embeddedBPos.end()) {
                        newIdx = (uint32_t)embeddedBEntries.size();
                        embeddedBEntries.push_back(idxB.byTabIdx.at(key));
                        embeddedBPos[key] = newIdx;
                    } else newIdx = it->second;
                    fa.idxB = newIdx;
                }
            }
        }
        for (size_t t = 0; t < idxB.tables.size(); t++)
            if (tabBRemap[t] == -2) tabBRemap[t] = embeddedBTabSlot;
    }

    if (!saveIdx.empty()) {
        filesystem::create_directories(filesystem::path(saveIdx).parent_path());
        FILE* idxF = fopen(saveIdx.c_str(), "wb");
        if (!idxF) { perror("save-index"); return 2; }
        string impPath = (maxWorkers > 0) ? (modName + ".Data") : modName;
        fwrite("C4IDX197", 1, 8, idxF);
        uint32_t hdr[7] = {(uint32_t)N, (uint32_t)chunkLog, (uint32_t)sDepth, (uint32_t)R, (uint32_t)T,
                           (uint32_t)modName.size(), (uint32_t)impPath.size()};
        fwrite(hdr, sizeof(uint32_t), 7, idxF);
        fwrite(modName.data(), 1, modName.size(), idxF);
        fwrite(impPath.data(), 1, impPath.size(), idxF);
        uint32_t nEnt = (uint32_t)aEntries.size();
        fwrite(&nEnt, sizeof(uint32_t), 1, idxF);
        for (const auto& e : aEntries) {
            fwrite(&e.first, sizeof(uint32_t), 1, idxF);
            fwrite(e.second.w, sizeof(uint64_t), 4, idxF);
        }
        fclose(idxF);
    }

    size_t nDouble = 0, nPlan = 0, nInternal = 0, nExtPy = 0, totalProofBits = 0;
    vector<string> sLeaves, pLeaves;
    if (!dryRun) { sLeaves.resize(nLeaves); pLeaves.resize(nLeaves); }

    for (size_t L = 0; L < nLeaves; L++) {
        BitStream sbs, pbs;
        for (size_t j = 0; j < chunkSz && L * chunkSz + j < N; j++) {
            const auto& fn = topoNodes[L * chunkSz + j];
            if (!dryRun) sbs.pushRaw196(fn.s196.w);
            pbs.push(fn.tag, 2);
            pbs.push(fn.sym ? 1 : 0, 1);
            pbs.push(fn.hasPy ? 1 : 0, 1);
            pbs.push(fn.hasExtPy ? 1 : 0, 1);
            if (fn.hasPy) {
                if (!fn.hasExtPy) {
                    for (int c = 0; c < 7; c++) pbs.push(fn.pw[c].pyAll, 5);
                } else {
                    nExtPy++;
                    for (int c = 0; c < 7; c++) {
                        const auto& p = fn.pw[c];
                        pbs.push(p.pyAll, 5);
                        if (p.pyAll > 0) {
                            pushCellWit(pbs, p.witAll, false);
                            if (p.pyAll < R + 4 && p.witAll.src != 1) {
                                pbs.push(p.pyLow, 5);
                                if (p.pyLow > 0) {
                                    pbs.push(p.srcL, 1);
                                    if (p.srcL == 1) { pbs.push(p.dirL, 2); pbs.push(p.offL, 2); }
                                }
                            }
                        }
                    }
                }
            }
            if (fn.tag == 0) {
                nDouble++;
                pbs.push(fn.c1, 3); pushCellWit(pbs, fn.dw1, true);
                pbs.push(fn.c2, 3); pushCellWit(pbs, fn.dw2, true);
            } else if (fn.tag == 1) {
                nPlan++;
                pbs.push(fn.planW.mode, 1); pbs.push(fn.planW.m, 3);
                if (fn.planW.mode == 1) { pbs.push(fn.planW.y, 5); pushCellWit(pbs, fn.planW.cw, true); }
            } else {
                nInternal++;
                for (const auto& fa : fn.actions) pushAction(pbs, fa, tabBRemap);
            }
        }
        totalProofBits += pbs.bitLen;
        if (!dryRun) { sLeaves[L] = sbs.toHex(); pLeaves[L] = pbs.toHex(); }
    }

    string usedBStr;
    for (size_t i = 0; i < usedBTabs.size(); i++) {
        uint16_t t = usedBTabs[i];
        if (i) usedBStr += ",";
        usedBStr += idxB.tables[t].modName + "(" + to_string(bUseCount[t]) + ")";
    }

    if (dryRun) {
        printf("DRY-RUN12 OK %s : N=%zu (dbl=%zu plan=%zu node=%zu extPy=%zu), pairs=%zu, A-entries=%zu, avg_proof=%.1f b/st, usedB=[%s]\n",
               inPath, N, nDouble, nPlan, nInternal, nExtPy, nPair, aEntries.size(), (double)totalProofBits / N, usedBStr.c_str());
        return 0;
    }

    size_t nShards = (nLeaves + ((size_t)1 << shardD) - 1) >> shardD;
    auto emitTopTreeTo = [&](FILE* out, const char* prefix) {
        auto rec = [&](auto&& self, int depth, size_t pref) -> void {
            size_t firstLeaf = pref << depth;
            if (firstLeaf >= nLeaves) { fputs("PTree.empty", out); return; }
            if (depth == shardD) { fprintf(out, "%s_%zu", prefix, pref); return; }
            fputs("(PTree.node ", out);
            self(self, depth - 1, pref * 2); fputc(' ', out);
            self(self, depth - 1, pref * 2 + 1); fputc(')', out);
        };
        rec(rec, sDepth, 0);
    };

    string onlyRootHex, onlyRootProofHex;
    if (hasOnlyRoot) {
        FinalAction fa{onlyRootAct.r, onlyRootAct.seal, onlyRootAct.immCol, onlyRootAct.immWit, onlyRootAct.low196, false, false, 0, 0, 0, {}};
        for (const auto& ch : onlyRootAct.children) {
            uint32_t vRaw = rawMap.at(ch.canon);
            uint32_t vTopo = rawToTopo[vRaw];
            bool mir = !(topoNodes[vTopo].s196 == ch.s196);
            fa.children.push_back(FinalChild{mir, vTopo});
        }
        BitStream rbs; pushAction(rbs, fa, tabBRemap);
        onlyRootHex = hex196(pack196(onlyRootState));
        onlyRootProofHex = rbs.toHex();
    }

    if (maxWorkers > 0) {
        int nWorkers = (int)min((size_t)maxWorkers, nShards);
        if (nWorkers < 1) nWorkers = 1;
        string subDir = outDir + "/" + modName;
        filesystem::create_directories(subDir);
        for (const auto& entry : filesystem::directory_iterator(subDir)) {
            string fn = entry.path().filename().string();
            if (fn.size() >= 6 && fn[0] == 'W' && fn.ends_with(".lean"))
                filesystem::remove(entry.path());
        }

        // 1. Emit Data.lean (imports ONLY Stage-1 Data modules for table196!)
        {
            FILE* out = fopen((subDir + "/Data.lean").c_str(), "w");
            if (!out) { perror("Data.lean"); return 2; }
            fprintf(out, "import C4W7.Check1213Core\n");
            for (uint16_t t : importedBTabs)
                fprintf(out, "import C4W7.Certs.%s\n", idxB.tables[t].importPath.c_str());
            fprintf(out, "\nnamespace C4W7.Certs.%s\n", modName.c_str());
            fprintf(out, "open C4W7.PackTree C4W7.Check78Core C4W7.Check1213Core\n\n");
            if (!embeddedBEntries.empty()) {
                emitEmbeddedTable196(out, "embeddedBTable", embeddedBEntries);
                fprintf(out, "\n");
            }
            for (size_t k = 0; k < nShards; k++) {
                fprintf(out, "noncomputable def sSub_%zu : PTree :=\n  ", k);
                emitPTree(out, sLeaves, shardD, k << shardD);
                fprintf(out, "\nnoncomputable def pSub_%zu : PTree :=\n  ", k);
                emitPTree(out, pLeaves, shardD, k << shardD);
                fprintf(out, "\n");
            }
            fprintf(out, "\nnoncomputable def stateTree : PTree :=\n  ");
            emitTopTreeTo(out, "sSub");
            fprintf(out, "\n\nnoncomputable def proofTree : PTree :=\n  ");
            emitTopTreeTo(out, "pSub");
            fprintf(out, "\n\nnoncomputable def dag : C12Dag := {\n");
            fprintf(out, "  cfg := { cap := %d, R := %d }\n", CAP, R);
            fprintf(out, "  numNodes := %zu\n", N);
            fprintf(out, "  chunkLog := %d\n", chunkLog);
            fprintf(out, "  stateDepth := %d\n", sDepth);
            fprintf(out, "  stateTree := stateTree\n");
            fprintf(out, "  bTables := [");
            for (size_t i = 0; i < importedBTabs.size(); i++) {
                if (i) fprintf(out, ", ");
                fprintf(out, "C4W7.Certs.%s.table196", idxB.tables[importedBTabs[i]].modName.c_str());
            }
            if (!embeddedBEntries.empty()) {
                if (!importedBTabs.empty()) fprintf(out, ", ");
                fprintf(out, "embeddedBTable");
            }
            fprintf(out, "]\n}\n\n");
            fprintf(out, "noncomputable def table196 : StateTable196 := dag.toTable196\n\n");
            if (hasOnlyRoot) {
                fprintf(out, "def root196 : Nat := nat_lit %s\n", onlyRootHex.c_str());
                fprintf(out, "def rootWm : Nat := %d\n", onlyWm);
                fprintf(out, "def rootProof : Nat := nat_lit %s\n", onlyRootProofHex.c_str());
            }
            if (!rootRefs.empty()) {
                fprintf(out, "def rootList : List (Nat × Nat × Bool) := [\n");
                for (size_t i = 0; i < rootRefs.size(); i++) {
                    uint32_t vTopo = rawToTopo[rootRefs[i].second];
                    bool mir = !(topoNodes[vTopo].s196 == rootRefs[i].first);
                    fprintf(out, "  (nat_lit %s, %u, %s)%s\n",
                            hex196(rootRefs[i].first).c_str(), vTopo, mir ? "true" : "false",
                            (i + 1 < rootRefs.size()) ? "," : "");
                }
                fprintf(out, "]\n");
            }
            fprintf(out, "\nend C4W7.Certs.%s\n", modName.c_str());
            fclose(out);
        }

        // 2. Emit workers W00..W{nWorkers-1}
        for (int w = 0; w < nWorkers; w++) {
            char wname[32]; sprintf(wname, "W%02d", w);
            FILE* out = fopen((subDir + "/" + wname + ".lean").c_str(), "w");
            if (!out) { perror("worker"); return 2; }
            fprintf(out, "import C4W7.Certs.%s.Data\n\n", modName.c_str());
            fprintf(out, "namespace C4W7.Certs.%s\n", modName.c_str());
            fprintf(out, "open C4W7.PackTree C4W7.Check78Core C4W7.Check1213Core\n\n");
            for (size_t k = (size_t)w; k < nShards; k += (size_t)nWorkers)
                fprintf(out, "theorem chk_%zu : checkSubtree12 dag %d %zu sSub_%zu pSub_%zu = true := by decide +kernel\n",
                        k, shardD, k, k, k);
            fprintf(out, "\nend C4W7.Certs.%s\n", modName.c_str());
            fclose(out);
        }

        // 3. Emit Cert.lean
        {
            FILE* out = fopen((subDir + "/Cert.lean").c_str(), "w");
            if (!out) { perror("Cert.lean"); return 2; }
            fprintf(out, "import C4W7.Certs.%s.Data\n", modName.c_str());
            for (int w = 0; w < nWorkers; w++)
                fprintf(out, "import C4W7.Certs.%s.W%02d\n", modName.c_str(), w);
            fprintf(out, "\n/-! Source: `%s` | kind: `C4E%c` | N=%zu | pairs=%zu | A-entries=%zu | usedB=[%s] -/\n",
                    inPath, (char)kind, N, nPair, aEntries.size(), usedBStr.c_str());
            fprintf(out, "namespace C4W7.Certs.%s\n", modName.c_str());
            fprintf(out, "open C4W7.PackTree C4W7.Check78Core C4W7.Check1213Core\n\n");
            fprintf(out, "theorem all_ok : checkSubtree12 dag %d 0 stateTree proofTree = true :=\n  ", sDepth);
            emitCombine(out, "checkSubtree12", sDepth, 0, shardD, nLeaves);
            fprintf(out, "\n\ntheorem cert_ok : check12All dag proofTree = true := by\n");
            fprintf(out, "  unfold check12All\n");
            fprintf(out, "  have h1 : dag.cfg.valid = true := by decide\n");
            fprintf(out, "  have h2 : Nat.ble 1 dag.numNodes = true := by decide\n");
            fprintf(out, "  have h3 : checkSubtree12 dag dag.stateDepth 0 dag.stateTree proofTree = true := all_ok\n");
            fprintf(out, "  rw [h1, h2, h3]; rfl\n\n");
            if (hasOnlyRoot) {
                fprintf(out, "theorem only_root_ok : checkOnlyRoot12 dag root196 rootWm rootProof = true := by\n");
                fprintf(out, "  decide +kernel\n\n");
            }
            if (!rootRefs.empty()) {
                fprintf(out, "theorem root_list_ok : checkRoots12 dag rootList = true := by\n");
                fprintf(out, "  decide +kernel\n\n");
            }
            fprintf(out, "end C4W7.Certs.%s\n", modName.c_str());
            fclose(out);
        }

        printf("EXPORTED12_MULTI %s : N=%zu (dbl=%zu plan=%zu node=%zu extPy=%zu planUpRej=%zu), pairs=%zu, A-entries=%zu, depth=%d shardD=%d shards=%zu workers=%d, avg_proof=%.1f b/st, usedB=[%s] -> %s\n",
               modName.c_str(), N, nDouble, nPlan, nInternal, nExtPy, gPlanUpReject, nPair, aEntries.size(),
               sDepth, shardD, nShards, nWorkers, (double)totalProofBits / N, usedBStr.c_str(), subDir.c_str());
        return 0;
    }

    filesystem::create_directories(outDir);
    string leanPath = outDir + "/" + modName + ".lean";
    FILE* out = fopen(leanPath.c_str(), "w");
    if (!out) { perror("out"); return 2; }

    fprintf(out, "import C4W7.Check1213Core\n");
    for (uint16_t t : importedBTabs)
        fprintf(out, "import C4W7.Certs.%s\n", idxB.tables[t].importPath.c_str());
    fprintf(out, "\nnamespace C4W7.Certs.%s\n", modName.c_str());
    fprintf(out, "open C4W7.PackTree C4W7.Check78Core C4W7.Check1213Core\n\n");
    if (!embeddedBEntries.empty()) {
        emitEmbeddedTable196(out, "embeddedBTable", embeddedBEntries);
        fprintf(out, "\n");
    }

    for (size_t k = 0; k < nShards; k++) {
        fprintf(out, "private noncomputable def sSub_%zu : PTree :=\n  ", k);
        emitPTree(out, sLeaves, shardD, k << shardD);
        fprintf(out, "\nprivate noncomputable def pSub_%zu : PTree :=\n  ", k);
        emitPTree(out, pLeaves, shardD, k << shardD);
        fprintf(out, "\n");
    }

    fprintf(out, "\nnoncomputable def stateTree : PTree :=\n  ");
    emitTopTreeTo(out, "sSub");
    fprintf(out, "\n\nnoncomputable def proofTree : PTree :=\n  ");
    emitTopTreeTo(out, "pSub");

    fprintf(out, "\n\nnoncomputable def dag : C12Dag := {\n");
    fprintf(out, "  cfg := { cap := %d, R := %d }\n", CAP, R);
    fprintf(out, "  numNodes := %zu\n", N);
    fprintf(out, "  chunkLog := %d\n", chunkLog);
    fprintf(out, "  stateDepth := %d\n", sDepth);
    fprintf(out, "  stateTree := stateTree\n");
    fprintf(out, "  bTables := [");
    for (size_t i = 0; i < importedBTabs.size(); i++) {
        if (i) fprintf(out, ", ");
        fprintf(out, "C4W7.Certs.%s.table196", idxB.tables[importedBTabs[i]].modName.c_str());
    }
    if (!embeddedBEntries.empty()) {
        if (!importedBTabs.empty()) fprintf(out, ", ");
        fprintf(out, "embeddedBTable");
    }
    fprintf(out, "]\n}\n\n");
    fprintf(out, "noncomputable def table196 : StateTable196 := dag.toTable196\n\n");

    for (size_t k = 0; k < nShards; k++)
        fprintf(out, "private theorem chk_%zu : checkSubtree12 dag %d %zu sSub_%zu pSub_%zu = true := by decide +kernel\n",
                k, shardD, k, k, k);
    fprintf(out, "\ntheorem all_ok : checkSubtree12 dag %d 0 stateTree proofTree = true :=\n  ", sDepth);
    emitCombine(out, "checkSubtree12", sDepth, 0, shardD, nLeaves);
    fprintf(out, "\n\ntheorem cert_ok : check12All dag proofTree = true := by\n");
    fprintf(out, "  unfold check12All\n");
    fprintf(out, "  have h1 : dag.cfg.valid = true := by decide\n");
    fprintf(out, "  have h2 : Nat.ble 1 dag.numNodes = true := by decide\n");
    fprintf(out, "  have h3 : checkSubtree12 dag dag.stateDepth 0 dag.stateTree proofTree = true := all_ok\n");
    fprintf(out, "  rw [h1, h2, h3]; rfl\n\n");

    if (hasOnlyRoot) {
        fprintf(out, "theorem root_ok : checkOnlyRoot12 dag (nat_lit %s) %d (nat_lit %s) = true := by decide +kernel\n\n",
                onlyRootHex.c_str(), onlyWm, onlyRootProofHex.c_str());
    }
    if (!rootRefs.empty()) {
        fprintf(out, "theorem roots_ok : checkRoots12 dag [\n");
        for (size_t i = 0; i < rootRefs.size(); i++) {
            uint32_t vTopo = rawToTopo[rootRefs[i].second];
            bool mir = !(topoNodes[vTopo].s196 == rootRefs[i].first);
            fprintf(out, "  (nat_lit %s, %u, %s)%s\n",
                    hex196(rootRefs[i].first).c_str(), vTopo, mir ? "true" : "false",
                    (i + 1 < rootRefs.size()) ? "," : "");
        }
        fprintf(out, "] = true := by decide +kernel\n\n");
    }
    fprintf(out, "end C4W7.Certs.%s\n", modName.c_str());
    fclose(out);

    printf("EXPORTED12 %s : N=%zu (dbl=%zu plan=%zu node=%zu extPy=%zu), pairs=%zu, A-entries=%zu, depth=%d shardD=%d shards=%zu, avg_proof=%.1f b/st, usedB=[%s] -> %s\n",
           inPath, N, nDouble, nPlan, nInternal, nExtPy, nPair, aEntries.size(),
           sDepth, shardD, nShards, (double)totalProofBits / N, usedBStr.c_str(), leanPath.c_str());
    return 0;
}
} // namespace S12

// ============================================================================
// PART II: Stage 3 (check13: C4EF, cap=12, FILL=12, LOW=14, BOARD=17)
// ============================================================================
namespace S13 {
static const int ROWS = 17, CAP = 12, FILL = 12, LOW = 14, BOARD = 17;
static inline Set cell(int c, int r) { return (Set)1 << (c * 17 + r); }
struct Line { Set s; bool vert; };
static vector<Line> LINES;
struct State { Set B, W; int h[7], f[7]; };
static LKey keyOf(const State& s) {
    LKey k{0, 0, 0, 0};
    for (int i = 0; i < 7; i++) {
        uint64_t v = (uint64_t)((s.B >> (17 * i)) & 0x1FFFF);
        if (i < 3) k.a = k.a << 17 | v; else if (i < 6) k.b = k.b << 17 | v; else k.c = v;
        k.d = k.d << 7 | (uint64_t)(s.h[i] * 4 + s.f[i]);
    }
    return k;
}
static State mirrored(const State& s) {
    State t = s; t.B = t.W = 0;
    for (int c = 0; c < 7; c++) {
        t.B |= ((s.B >> (17 * c)) & 0x1FFFF) << (17 * (6 - c));
        t.W |= ((s.W >> (17 * c)) & 0x1FFFF) << (17 * (6 - c));
        t.h[6 - c] = s.h[c]; t.f[6 - c] = s.f[c];
    }
    return t;
}
static LKey canonKey(const State& s) { return min(keyOf(s), keyOf(mirrored(s)), lessLKey); }
static State175 pack175(const State& s) {
    BitStream bs;
    for (int c = 0; c < 7; c++) bs.push((uint64_t)((s.B >> (17 * c)) & 0x1FFFF), 19);
    for (int c = 0; c < 7; c++) bs.push((uint64_t)(s.h[c] | (s.f[c] << 4)), 6);
    while (bs.w.size() < 3) bs.w.push_back(0);
    return State175{{bs.w[0], bs.w[1], bs.w[2]}};
}
static bool realFour(Set x) { for (auto& l : LINES) if ((x & l.s) == l.s) return true; return false; }
static bool can(Set P, Set V, Set C) { for (auto& l : LINES) { Set t = l.vert ? V : P; if ((t & l.s) == l.s && (l.vert || (C & l.s) != l.s)) return true; } return false; }
static bool flat(Set P, Set C) { for (auto& l : LINES) if (!l.vert && (P & l.s) == l.s && (C & l.s) != l.s) return true; return false; }
static bool live(const State& s, int c) { return s.f[c] == OPEN || s.f[c] == SEALED; }
static bool oddCol(const State& s, int c) { return s.h[c] % 2 == 1; }
static bool sealedCol(const State& s, int c) { return s.f[c] != OPEN || s.h[c] >= CAP; }
static Set above(const State& s, int c, int step) { Set p = 0; for (int r = s.h[c]; r < BOARD; r += step) p |= cell(c, r); return p; }
static Set blackCells(const State& s) {
    Set occ = s.B | s.W, z = 0;
    for (auto& l : LINES) { if (l.s & s.W) continue; Set m = l.s & ~s.B; if (m && (m & (m - 1)) == 0) z |= m; }
    z &= ~occ;
    for (int c = 0; c < 7; c++) for (int r = LOW; r < ROWS; r++) z &= ~cell(c, r);
    return z;
}
static int poison(const State& s, Set bc, int c) { if (!live(s, c)) return 99; for (int y = s.h[c] + 1; y < ROWS; y += 2) if (bc & cell(c, y)) return y; return 99; }
static Set own(const State& s, Set bc, int c) {
    if (s.f[c] == FLIPPED) return above(s, c, 1);
    if (s.f[c] == CLOSED) { Set q = 0; for (int r = FILL + 1; r < BOARD; r += 2) q |= cell(c, r); return q; }
    Set p = 0; int lim = poison(s, bc, c);
    for (int r = s.h[c]; r < BOARD && r < lim; r += 2) p |= cell(c, r);
    return p;
}
static Set nextCells(const State& s, int c) { return s.h[c] < ROWS ? cell(c, s.h[c]) : 0; }
static Set coveredCells(const State& s) {
    Set k = 0;
    for (int c = 0; c < 7; c++) for (int r = 0; r < ROWS; r++) {
        bool y = (r <= s.h[c]) ? (r > 0 && (s.B & cell(c, r - 1))) : true;
        if (y) k |= cell(c, r);
    }
    return k;
}
static bool tempo(unsigned both, unsigned bo, Set P0, Set V0, const Set* U, Set C) {
    for (int w = 0; w < 7; w++) if (both >> w & 1) {
        unsigned rest = both & ~(1u << w); bool ok = false;
        if (can(P0, V0, C)) return false;
        for (int f = 0; f < 7 && !ok; f++) if ((rest | bo) >> f & 1) {
            Set Q = P0 | U[f];
            if (!flat(Q, C) && tempo(rest & ~(1u << f), bo & ~(1u << f), Q, V0, U, C)) ok = true;
        }
        if (!ok) return false;
    }
    return true;
}
static bool findPlanWit(const State& s, Set bc, uint8_t& outBits) {
    Set ow[7], U[7]; unsigned odd = 0, frz = 0;
    for (int c = 0; c < 7; c++) {
        ow[c] = own(s, bc, c); U[c] = above(s, c, 1);
        if (live(s, c) && oddCol(s, c)) { odd |= 1u << c; if (poison(s, bc, c) < 99) frz |= 1u << c; }
    }
    Set P = s.W, V = s.W, C = coveredCells(s);
    for (int c = 0; c < 7; c++) { P |= ow[c]; V |= ow[c] & nextCells(s, c); }
    if (frz && !can(P, V, C)) {
        for (int m = 0; m < 7; m++) if (frz >> m & 1)
            if (tempo(odd & ~frz, frz & ~(1u << m), P, V, U, C)) { outBits = (uint8_t)(m << 1); return true; }
    }
    for (int m = 0; m < 7; m++) if (s.f[m] == OPEN && s.h[m] < CAP && s.h[m] % 2 == 0) {
        int h = s.h[m], y = -1;
        for (int r = h + 2; r < LOW; r += 2) if (bc & cell(m, r)) { y = r; break; }
        if (y < 0 || poison(s, bc, m) < y) continue;
        Set Q = s.W, VV = s.W, mine = cell(m, y - 1), Um = 0;
        for (int r = h; r <= y - 2; r += 2) mine |= cell(m, r);
        for (int r = h; r < y; r++) Um |= cell(m, r);
        for (int c = 0; c < 7; c++) if (c != m) { Q |= ow[c]; VV |= ow[c] & nextCells(s, c); }
        Q |= mine; VV |= mine & (cell(m, h) | cell(m, h + 1));
        Set C2 = C & ~cell(m, y - 1);
        if (can(Q, VV, C2)) continue;
        Set U2[7]; memcpy(U2, U, sizeof U); U2[m] = Um;
        if (tempo((odd & ~frz) | (1u << m), frz, Q, VV, U2, C2)) {
            outBits = (uint8_t)(1u | (m << 1) | (y << 4));
            return true;
        }
    }
    return false;
}
static void drop(State& s, int c, int who) { (who ? s.W : s.B) |= cell(c, s.h[c]); s.h[c]++; }

static bool inBlockModel196(const State& s, State196& out) {
    uint32_t b3 = (uint32_t)((s.B >> (17 * 3)) & 0x1FFFF);
    if (s.f[3] != OPEN || s.h[3] != 11 || b3 != 0x555u) return false;
    uint32_t cb[7]; uint8_t hh[7], ff[7], mm[7];
    for (int c = 0; c < 7; c++) {
        if (c == 3) { cb[3] = 0x1555u; hh[3] = 13; ff[3] = OPEN; mm[3] = 0; continue; }
        uint32_t bc = (uint32_t)((s.B >> (17 * c)) & 0x1FFFF);
        int h = s.h[c], f = s.f[c];
        uint32_t low = bc & 63u;
        int upLen = h > 6 ? h - 6 : 0;
        uint32_t up = bc >> 6;
        if (f == CLOSED) {
            uint32_t up4 = up & 15u;
            if (upLen < 4 || (up4 != 10u && up4 != 5u)) return false;
            cb[c] = (h <= 12) ? (bc | (1u << 12)) : bc;
            hh[c] = 14; ff[c] = CLOSED; mm[c] = 0;
        } else if (upLen == 0) {
            cb[c] = low; hh[c] = (uint8_t)h; ff[c] = (uint8_t)f; mm[c] = 0;
        } else if ((upLen == 1 && up == 1u) || (upLen == 3 && up == 5u) || (upLen == 5 && up == 21u)) {
            cb[c] = low | (1u << 6); hh[c] = 7; ff[c] = (uint8_t)f; mm[c] = 0;
        } else if ((upLen == 2 && up == 2u) || (upLen == 4 && up == 10u)) {
            cb[c] = low; hh[c] = 6; ff[c] = (uint8_t)f; mm[c] = 0;
        } else if ((upLen == 3 && up == 6u) || (upLen == 5 && up == 22u)) {
            cb[c] = low; hh[c] = 7; ff[c] = (uint8_t)f; mm[c] = 1;
        } else if (h == 11 && (up & 15u) == 10u) {
            cb[c] = bc; hh[c] = 11; ff[c] = (uint8_t)f; mm[c] = 0;
        } else if (h >= 12) {
            uint8_t f2 = (f == OPEN) ? (uint8_t)SEALED : (uint8_t)f;
            if ((up & 15u) == 10u || (up & 63u) == 21u) {
                cb[c] = bc; hh[c] = (uint8_t)h; ff[c] = f2; mm[c] = 0;
            } else if ((up & 63u) == 22u) {
                cb[c] = bc & ~0x3C0u; hh[c] = (uint8_t)h; ff[c] = f2; mm[c] = 1;
            } else return false;
        } else return false;
    }
    out = pack196Cols(cb, hh, ff, mm);
    return true;
}

struct RawAction {
    int c;
    uint8_t r; // 0..13, 14=pair(250), 15=imm
    uint8_t seal; // sealM or immCol
    LKey childCanon;
    State175 child175;
    State196 tgt196; // for r==14
};
struct RawNode {
    State s; State175 s175;
    uint8_t tag; bool sym; uint8_t py[7]; uint8_t leafBits;
    vector<RawAction> actions;
};
static unordered_map<LKey, uint32_t, LKH> rawMap;
static vector<RawNode> rawNodes;

static void checkStateValid(const State& s, Set& bc, int thrCols[7], int& thr) {
    for (int c = 0; c < 7; c++) {
        bool filled = (s.f[c] == CLOSED);
        if (filled) { if (s.h[c] != FILL && s.h[c] != FILL + 1) fail("S13 filled h"); continue; }
        if (s.h[c] > CAP + 1) fail("S13 col too high");
        if (s.f[c] == FLIPPED && s.h[c] % 2 == 0) fail("S13 flip even");
    }
    bc = blackCells(s);
    Set WP = s.W, WV = s.W, CV = coveredCells(s);
    for (int c = 0; c < 7; c++) if (sealedCol(s, c)) { Set o = own(s, bc, c); WP |= o; WV |= o & nextCells(s, c); }
    if (realFour(s.B)) fail("S13 black four");
    if (can(WP, WV, CV)) fail("S13 white wins sealed");
    thr = 0;
    for (int c = 0; c < 7; c++) if (!sealedCol(s, c)) {
        Set x = cell(c, s.h[c]);
        if (can(WP | x, WV | x, CV)) fail("S13 white wins at once");
        if (bc & x) thrCols[thr++] = c;
    }
}

static RawAction parseReplyAction(const State& s, int a, vector<State>& nextStates) {
    int c = a % 7; State t = s; int fresh = -1;
    if (a < 7) { drop(t, c, 1); if (t.h[c] == CAP) fresh = c; }
    else { t.f[c] = CLOSED; for (int r = s.h[c]; r < FILL; r++) drop(t, c, (r - s.h[c]) % 2 ? 0 : 1); }
    bool open[7]; Set b2 = blackCells(t); int immCol = -1;
    for (int d = 0; d < 7; d++) {
        open[d] = t.f[d] == OPEN && (t.h[d] < CAP || d == fresh);
        if (open[d] && (b2 & cell(d, t.h[d]))) { if (immCol < 0) immCol = d; }
    }
    if (immCol >= 0) return RawAction{c, 15, (uint8_t)immCol, LKey{}, State175{}, State196{}};
    int r = rd(), m = rd();
    if (r == 250) {
        State196 tgt;
        if (a != 3 || m != 0 || !inBlockModel196(s, tgt)) fail("S13 centre pair does not fit");
        return RawAction{c, 14, 0, LKey{}, State175{}, tgt};
    }
    if (r < 7) { if (!open[r]) fail("S13 reply not open"); drop(t, r, 0); }
    else if (r < 14) {
        int d = r - 7;
        if (open[d] || !live(t, d) || t.h[d] % 2 == 0 || !sealedCol(t, d)) fail("S13 illegal tempo");
        t.f[d] = FLIPPED;
    } else fail("S13 bad reply");
    for (int d = 0; d < 7; d++) if (m >> d & 1) { if (t.f[d] != OPEN) fail("S13 seal twice"); t.f[d] = SEALED; }
    nextStates.push_back(t);
    return RawAction{c, (uint8_t)r, (uint8_t)m, canonKey(t), pack175(t), State196{}};
}

static uint32_t parseVisit(const State& s) {
    LKey ck = canonKey(s);
    auto it = rawMap.find(ck);
    if (it != rawMap.end()) return it->second;
    uint32_t myRaw = (uint32_t)rawNodes.size();
    rawMap[ck] = myRaw;
    rawNodes.push_back(RawNode{});
    rawNodes[myRaw].s = s; rawNodes[myRaw].s175 = pack175(s);
    memset(rawNodes[myRaw].py, 0, 7);

    Set bc; int thrCols[7], thr = 0;
    checkStateValid(s, bc, thrCols, thr);

    auto recordPoisons = [&](bool includeOpen) {
        for (int c = 0; c < 7; c++) if (includeOpen || sealedCol(s, c)) {
            int p = poison(s, bc, c);
            if (p < 99) { if (p <= 0 || p >= 16) fail("S13 py range"); rawNodes[myRaw].py[c] = (uint8_t)p; }
        }
    };
    uint8_t tag = rd();
    if (tag == 'L') {
        if (thr >= 2) {
            rawNodes[myRaw].tag = 0; rawNodes[myRaw].sym = false;
            recordPoisons(false);
            rawNodes[myRaw].leafBits = (uint8_t)(thrCols[0] | (thrCols[1] << 3));
            return myRaw;
        }
        uint8_t pb = 0;
        if (!findPlanWit(s, bc, pb)) fail("S13 leaf not justified");
        rawNodes[myRaw].tag = 1; rawNodes[myRaw].sym = false;
        recordPoisons(true);
        rawNodes[myRaw].leafBits = pb;
        return myRaw;
    }
    if (tag != 'N') fail("S13 bad tag");
    rawNodes[myRaw].tag = 2;
    bool sym = (keyOf(s) == keyOf(mirrored(s)));
    rawNodes[myRaw].sym = sym;
    recordPoisons(false);

    int acts = 0; vector<State> nextStates; vector<RawAction> actsVec;
    for (int a = 0; a < 14; a++) {
        int c = a % 7; bool legal;
        if (a < 7) legal = !sealedCol(s, c);
        else legal = sealedCol(s, c) && live(s, c) && s.h[c] % 2 == 1 && poison(s, bc, c) == 99;
        if (!legal) continue;
        acts++;
        if (sym && c > 3) continue;
        actsVec.push_back(parseReplyAction(s, a, nextStates));
    }
    if (!acts) fail("S13 no legal acts");
    sort(actsVec.begin(), actsVec.end(), [](const RawAction& x, const RawAction& y) { return x.c < y.c; });
    rawNodes[myRaw].actions = std::move(actsVec);
    for (const State& nt : nextStates) parseVisit(nt);
    return myRaw;
}

struct FinalAction {
    uint8_t r, seal;
    bool mir; uint32_t childIdx;
    State196 tgt196;
    uint16_t tabA, tabB; bool mirA, mirB; uint32_t idxA, idxB;
};
struct FinalNode {
    State175 s175; uint8_t tag; bool sym; uint8_t py[7]; uint8_t leafBits;
    vector<FinalAction> actions;
};
static vector<int> rawMark;
static vector<uint32_t> rawToTopo;
static vector<FinalNode> topoNodes;

// Iterative post-order DFS for check13 (stack-safe on 2.4M+ nodes)
static uint32_t topoDfs(uint32_t rootU) {
    if (rawMark[rootU] == 2) return rawToTopo[rootU];
    struct Frame { uint32_t u; size_t edgeIdx; };
    vector<Frame> st;
    rawMark[rootU] = 1;
    st.push_back({rootU, 0});
    while (!st.empty()) {
        auto& fr = st.back();
        const RawNode& rn = rawNodes[fr.u];
        if (rn.tag == 2 && fr.edgeIdx < rn.actions.size()) {
            const auto& act = rn.actions[fr.edgeIdx++];
            if (act.r >= 14) continue;
            uint32_t vRaw = rawMap.at(act.childCanon);
            if (rawMark[vRaw] == 0) {
                rawMark[vRaw] = 1;
                st.push_back({vRaw, 0});
            } else if (rawMark[vRaw] == 1) {
                fprintf(stderr, "CYCLE DETECTED in check13!\n"); exit(1);
            }
            continue;
        }
        uint32_t u = fr.u;
        st.pop_back();
        FinalNode fn; fn.s175 = rn.s175; fn.tag = rn.tag; fn.sym = rn.sym;
        memcpy(fn.py, rn.py, 7); fn.leafBits = rn.leafBits;
        if (rn.tag == 2) {
            for (const auto& act : rn.actions) {
                FinalAction fa{act.r, act.seal, false, 0, act.tgt196, 0, 0, false, false, 0, 0};
                if (act.r < 14) {
                    uint32_t vRaw = rawMap.at(act.childCanon);
                    uint32_t vTopo = rawToTopo[vRaw];
                    fa.childIdx = vTopo;
                    if (!(topoNodes[vTopo].s175 == act.child175)) {
                        if (!(pack175(mirrored(rawNodes[vRaw].s)) == act.child175)) fail("S13 child175 mismatch");
                        fa.mir = true;
                    }
                }
                fn.actions.push_back(fa);
            }
        }
        uint32_t myTopo = (uint32_t)topoNodes.size();
        for (const auto& fa : fn.actions) if (fa.r < 14 && fa.childIdx >= myTopo) fail("S13 topo violated");
        topoNodes.push_back(std::move(fn));
        rawToTopo[u] = myTopo;
        rawMark[u] = 2;
    }
    return rawToTopo[rootU];
}

static void pushAction(BitStream& pbs, const FinalAction& fa, const vector<int>& remapA, const vector<int>& remapB) {
    pbs.push(fa.r, 4);
    if (fa.r == 15) {
        pbs.push(fa.seal, 3);
    } else if (fa.r == 14) {
        pbs.push(remapA[fa.tabA], 4); pbs.push(fa.mirA ? 1 : 0, 1); pbs.push(fa.idxA, 26);
        pbs.push(remapB[fa.tabB], 4); pbs.push(fa.mirB ? 1 : 0, 1); pbs.push(fa.idxB, 26);
    } else {
        pbs.push(fa.seal, 7); pbs.push(fa.mir ? 1 : 0, 1); pbs.push(fa.childIdx, 26);
    }
}

static int run(const char* inPath, const string& outDir, const string& modName,
               int chunkLog, int shardD, int maxWorkers, bool dryRun, bool subdagPair,
               bool embedOthers, const unordered_set<string>& importMods,
               const LooseIndex& idxA, const LooseIndex& idxB) {
    for (int c = 0; c < 7; c++) if (rd() != 12) fail("S13 cap != 12");
    int hx = rd(), n0 = rd(), so = rd(), fi = rd();
    if (hx || n0 || so || fi != 12) fail("S13 mode");
    for (int c = 0; c < 7; c++) for (int r = 0; r < BOARD; r++) for (int k = 0; k < 4; k++) {
        int dc = k ? 1 : 0, dr = k == 0 ? 1 : k == 1 ? 0 : k == 2 ? 1 : -1;
        int ec = c + 3 * dc, er = r + 3 * dr;
        if (ec > 6 || er < 0 || er >= BOARD) continue;
        Line l; l.s = 0; l.vert = (k == 0);
        for (int i = 0; i < 4; i++) l.s |= cell(c + i * dc, r + i * dr);
        LINES.push_back(l);
    }
    State s; memset(&s, 0, sizeof s);
    int n = rd();
    for (int i = 0; i < n; i++) {
        int c = rd(); if (c > 6) fail("S13 history");
        drop(s, c, i % 2);
        if (realFour(s.B) || realFour(s.W)) fail("S13 history over");
    }
    int tr0 = rd(), wm = rd(), b = rd();
    if (tr0 || b != 255 || wm >= 7 || n % 2 == 0) fail("S13 expected wm<7 b=255");

    rawMap.reserve(1 << 20);
    Set bc; int thrCols[7], thr = 0;
    checkStateValid(s, bc, thrCols, thr);
    if (sealedCol(s, wm)) fail("S13 wm sealed");
    vector<State> nextStates;
    RawAction rootAct = parseReplyAction(s, wm, nextStates);
    for (const State& nt : nextStates) parseVisit(nt);
    if (pos != D.size()) fail("S13 extra bytes");

    rawMark.assign(rawNodes.size(), 0);
    rawToTopo.assign(rawNodes.size(), 0);
    topoNodes.reserve(rawNodes.size());
    bool hasOnlyRoot = true;
    if (subdagPair) {
        vector<uint32_t> pairRoots;
        for (uint32_t u = 0; u < rawNodes.size(); u++) {
            if (rawNodes[u].tag != 2) continue;
            for (const auto& a : rawNodes[u].actions)
                if (a.r == 14) { pairRoots.push_back(u); break; }
        }
        if (pairRoots.empty()) fail("S13 no r==14 node found");
        size_t bestSz = (size_t)-1; uint32_t bestU = pairRoots[0];
        for (size_t k = 0; k < min(pairRoots.size(), (size_t)64); k++) {
            rawMark.assign(rawNodes.size(), 0);
            topoNodes.clear();
            topoDfs(pairRoots[k]);
            if (topoNodes.size() < bestSz) { bestSz = topoNodes.size(); bestU = pairRoots[k]; }
        }
        rawMark.assign(rawNodes.size(), 0);
        rawToTopo.assign(rawNodes.size(), 0);
        topoNodes.clear();
        topoDfs(bestU);
        hasOnlyRoot = false;
    } else {
        for (uint32_t u = 0; u < rawNodes.size(); u++) topoDfs(u);
    }

    vector<size_t> aUse(idxA.tables.size(), 0), bUse(idxB.tables.size(), 0);
    size_t nPair = 0;
    for (auto& fn : topoNodes) {
        if (fn.tag != 2) continue;
        for (auto& fa : fn.actions) {
            if (fa.r != 14) continue;
            nPair++;
            if (!idxA.findCover(fa.tgt196, fa.tabA, fa.idxA, fa.mirA))
                fail("S13 r==250 target NOT covered in Stage-2 A tables!");
            if (!idxB.findCover(fa.tgt196, fa.tabB, fa.idxB, fa.mirB))
                fail("S13 r==250 target NOT covered in Stage-1 B tables!");
            aUse[fa.tabA]++; bUse[fa.tabB]++;
        }
    }
    vector<int> remapA(idxA.tables.size(), -1), remapB(idxB.tables.size(), -1);
    vector<uint16_t> usedA, usedB, impA, impB;
    vector<State196> embA, embB;
    unordered_map<uint64_t, uint32_t> embAPos, embBPos;
    bool hasEmbA = false, hasEmbB = false;
    for (size_t t = 0; t < idxA.tables.size(); t++) if (aUse[t] > 0) {
        usedA.push_back((uint16_t)t);
        if (embedOthers && !importMods.count(idxA.tables[t].modName)) { remapA[t] = -2; hasEmbA = true; }
        else { remapA[t] = (int)impA.size(); impA.push_back((uint16_t)t); }
    }
    for (size_t t = 0; t < idxB.tables.size(); t++) if (bUse[t] > 0) {
        usedB.push_back((uint16_t)t);
        if (embedOthers && !importMods.count(idxB.tables[t].modName)) { remapB[t] = -2; hasEmbB = true; }
        else { remapB[t] = (int)impB.size(); impB.push_back((uint16_t)t); }
    }
    if (hasEmbA || hasEmbB) {
        for (auto& fn : topoNodes) if (fn.tag == 2) for (auto& fa : fn.actions) if (fa.r == 14) {
            if (remapA[fa.tabA] == -2) {
                uint64_t k = ((uint64_t)fa.tabA << 32) | fa.idxA;
                auto it = embAPos.find(k);
                if (it == embAPos.end()) { uint32_t ni = (uint32_t)embA.size(); embA.push_back(idxA.byTabIdx.at(k)); embAPos[k] = ni; fa.idxA = ni; }
                else fa.idxA = it->second;
            }
            if (remapB[fa.tabB] == -2) {
                uint64_t k = ((uint64_t)fa.tabB << 32) | fa.idxB;
                auto it = embBPos.find(k);
                if (it == embBPos.end()) { uint32_t ni = (uint32_t)embB.size(); embB.push_back(idxB.byTabIdx.at(k)); embBPos[k] = ni; fa.idxB = ni; }
                else fa.idxB = it->second;
            }
        }
        for (size_t t = 0; t < idxA.tables.size(); t++) if (remapA[t] == -2) remapA[t] = (int)impA.size();
        for (size_t t = 0; t < idxB.tables.size(); t++) if (remapB[t] == -2) remapB[t] = (int)impB.size();
    }

    size_t N = topoNodes.size();
    size_t chunkSz = (size_t)1 << chunkLog;
    size_t nLeaves = (N + chunkSz - 1) / chunkSz;
    int sDepth = ceilLog2(nLeaves);
    if (shardD > sDepth) shardD = sDepth;

    size_t nDouble = 0, nPlan = 0, nInternal = 0, totalProofBits = 0;
    vector<string> sLeaves, pLeaves;
    if (!dryRun) { sLeaves.resize(nLeaves); pLeaves.resize(nLeaves); }
    for (size_t L = 0; L < nLeaves; L++) {
        BitStream sbs, pbs;
        for (size_t j = 0; j < chunkSz && L * chunkSz + j < N; j++) {
            const auto& fn = topoNodes[L * chunkSz + j];
            if (!dryRun) sbs.pushRaw175(fn.s175.w);
            bool hasPy = false; for (int c = 0; c < 7; c++) if (fn.py[c]) hasPy = true;
            pbs.push(fn.tag, 2); pbs.push(fn.sym ? 1 : 0, 1); pbs.push(hasPy ? 1 : 0, 1);
            if (hasPy) for (int c = 0; c < 7; c++) pbs.push(fn.py[c], 4);
            if (fn.tag == 0) { nDouble++; pbs.push(fn.leafBits, 6); }
            else if (fn.tag == 1) { nPlan++; pbs.push(fn.leafBits, 8); }
            else { nInternal++; for (const auto& fa : fn.actions) pushAction(pbs, fa, remapA, remapB); }
        }
        totalProofBits += pbs.bitLen;
        if (!dryRun) { sLeaves[L] = sbs.toHex(); pLeaves[L] = pbs.toHex(); }
    }

    string strA, strB;
    for (size_t i = 0; i < usedA.size(); i++) { if (i) strA += ","; strA += idxA.tables[usedA[i]].modName + "(" + to_string(aUse[usedA[i]]) + ")"; }
    for (size_t i = 0; i < usedB.size(); i++) { if (i) strB += ","; strB += idxB.tables[usedB[i]].modName + "(" + to_string(bUse[usedB[i]]) + ")"; }

    if (dryRun) {
        printf("DRY-RUN13 OK %s : N=%zu (dbl=%zu plan=%zu node=%zu), pairs=%zu, avg_proof=%.1f b/st, usedA=[%s], usedB=[%s]\n",
               inPath, N, nDouble, nPlan, nInternal, nPair, (double)totalProofBits / N, strA.c_str(), strB.c_str());
        return 0;
    }

    size_t nShards = (nLeaves + ((size_t)1 << shardD) - 1) >> shardD;
    auto emitTopTreeTo = [&](FILE* out, const char* prefix) {
        auto rec = [&](auto&& self, int depth, size_t pref) -> void {
            size_t firstLeaf = pref << depth;
            if (firstLeaf >= nLeaves) { fputs("PTree.empty", out); return; }
            if (depth == shardD) { fprintf(out, "%s_%zu", prefix, pref); return; }
            fputs("(PTree.node ", out);
            self(self, depth - 1, pref * 2); fputc(' ', out);
            self(self, depth - 1, pref * 2 + 1); fputc(')', out);
        };
        rec(rec, sDepth, 0);
    };

    string root175Hex, rootProofHex;
    if (hasOnlyRoot) {
        FinalAction rfa{rootAct.r, rootAct.seal, false, 0, rootAct.tgt196, 0, 0, false, false, 0, 0};
        if (rootAct.r < 14) {
            uint32_t vRaw = rawMap.at(rootAct.childCanon);
            uint32_t vTopo = rawToTopo[vRaw];
            rfa.childIdx = vTopo;
            rfa.mir = !(topoNodes[vTopo].s175 == rootAct.child175);
        }
        BitStream rbs; pushAction(rbs, rfa, remapA, remapB);
        root175Hex = hex175(pack175(s));
        rootProofHex = rbs.toHex();
    }

    if (maxWorkers > 0) {
        int nWorkers = (int)min((size_t)maxWorkers, nShards);
        if (nWorkers < 1) nWorkers = 1;
        string subDir = outDir + "/" + modName;
        filesystem::create_directories(subDir);
        for (const auto& entry : filesystem::directory_iterator(subDir)) {
            string fn = entry.path().filename().string();
            if (fn.size() >= 6 && fn[0] == 'W' && fn.ends_with(".lean"))
                filesystem::remove(entry.path());
        }

        // 1. Emit Data.lean (imports ONLY Stage-2 A Data and Stage-1 B Data modules!)
        {
            FILE* out = fopen((subDir + "/Data.lean").c_str(), "w");
            if (!out) { perror("Data.lean"); return 2; }
            fprintf(out, "import C4W7.Check1213Core\n");
            for (uint16_t t : impA) fprintf(out, "import C4W7.Certs.%s\n", idxA.tables[t].importPath.c_str());
            for (uint16_t t : impB) fprintf(out, "import C4W7.Certs.%s\n", idxB.tables[t].importPath.c_str());
            fprintf(out, "\nnamespace C4W7.Certs.%s\n", modName.c_str());
            fprintf(out, "open C4W7.PackTree C4W7.Check78Core C4W7.Check1213Core\n\n");
            if (!embA.empty()) { emitEmbeddedTable196(out, "embeddedATable", embA); fprintf(out, "\n"); }
            if (!embB.empty()) { emitEmbeddedTable196(out, "embeddedBTable", embB); fprintf(out, "\n"); }
            for (size_t k = 0; k < nShards; k++) {
                fprintf(out, "noncomputable def sSub_%zu : PTree :=\n  ", k);
                emitPTree(out, sLeaves, shardD, k << shardD);
                fprintf(out, "\nnoncomputable def pSub_%zu : PTree :=\n  ", k);
                emitPTree(out, pLeaves, shardD, k << shardD);
                fprintf(out, "\n");
            }
            fprintf(out, "\nnoncomputable def stateTree : PTree :=\n  "); emitTopTreeTo(out, "sSub");
            fprintf(out, "\n\nnoncomputable def proofTree : PTree :=\n  "); emitTopTreeTo(out, "pSub");
            fprintf(out, "\n\nnoncomputable def dag : C13Dag := {\n");
            fprintf(out, "  numNodes := %zu\n  chunkLog := %d\n  stateDepth := %d\n  stateTree := stateTree\n", N, chunkLog, sDepth);
            fprintf(out, "  aTables := [");
            for (size_t i = 0; i < impA.size(); i++) { if (i) fprintf(out, ", "); fprintf(out, "C4W7.Certs.%s.table196", idxA.tables[impA[i]].modName.c_str()); }
            if (!embA.empty()) { if (!impA.empty()) fprintf(out, ", "); fprintf(out, "embeddedATable"); }
            fprintf(out, "]\n  bTables := [");
            for (size_t i = 0; i < impB.size(); i++) { if (i) fprintf(out, ", "); fprintf(out, "C4W7.Certs.%s.table196", idxB.tables[impB[i]].modName.c_str()); }
            if (!embB.empty()) { if (!impB.empty()) fprintf(out, ", "); fprintf(out, "embeddedBTable"); }
            fprintf(out, "]\n}\n\n");
            if (hasOnlyRoot) {
                fprintf(out, "def root175 : Nat := nat_lit %s\n", root175Hex.c_str());
                fprintf(out, "def rootWm : Nat := %d\n", wm);
                fprintf(out, "def rootProof : Nat := nat_lit %s\n", rootProofHex.c_str());
            }
            fprintf(out, "\nend C4W7.Certs.%s\n", modName.c_str());
            fclose(out);
        }

        // 2. Emit workers W00..W{nWorkers-1}
        for (int w = 0; w < nWorkers; w++) {
            char wname[32]; sprintf(wname, "W%02d", w);
            FILE* out = fopen((subDir + "/" + wname + ".lean").c_str(), "w");
            if (!out) { perror("worker"); return 2; }
            fprintf(out, "import C4W7.Certs.%s.Data\n\n", modName.c_str());
            fprintf(out, "namespace C4W7.Certs.%s\n", modName.c_str());
            fprintf(out, "open C4W7.PackTree C4W7.Check78Core C4W7.Check1213Core\n\n");
            for (size_t k = (size_t)w; k < nShards; k += (size_t)nWorkers)
                fprintf(out, "theorem chk_%zu : checkSubtree13 dag %d %zu sSub_%zu pSub_%zu = true := by decide +kernel\n",
                        k, shardD, k, k, k);
            fprintf(out, "\nend C4W7.Certs.%s\n", modName.c_str());
            fclose(out);
        }

        // 3. Emit Cert.lean
        {
            FILE* out = fopen((subDir + "/Cert.lean").c_str(), "w");
            if (!out) { perror("Cert.lean"); return 2; }
            fprintf(out, "import C4W7.Certs.%s.Data\n", modName.c_str());
            for (int w = 0; w < nWorkers; w++)
                fprintf(out, "import C4W7.Certs.%s.W%02d\n", modName.c_str(), w);
            fprintf(out, "\n/-! Source: `%s` | kind: `C4EF` | N=%zu | pairs=%zu | usedA=[%s] | usedB=[%s] -/\n",
                    inPath, N, nPair, strA.c_str(), strB.c_str());
            fprintf(out, "namespace C4W7.Certs.%s\n", modName.c_str());
            fprintf(out, "open C4W7.PackTree C4W7.Check78Core C4W7.Check1213Core\n\n");
            fprintf(out, "theorem all_ok : checkSubtree13 dag %d 0 stateTree proofTree = true :=\n  ", sDepth);
            emitCombine(out, "checkSubtree13", sDepth, 0, shardD, nLeaves);
            fprintf(out, "\n\ntheorem cert_ok : check13All dag proofTree = true := by\n");
            fprintf(out, "  unfold check13All\n");
            fprintf(out, "  have h1 : Nat.ble 1 dag.numNodes = true := by decide\n");
            fprintf(out, "  have h2 : checkSubtree13 dag dag.stateDepth 0 dag.stateTree proofTree = true := all_ok\n");
            fprintf(out, "  rw [h1, h2]; rfl\n\n");
            if (hasOnlyRoot) {
                fprintf(out, "theorem only_root_ok : checkOnlyRoot13 dag root175 rootWm rootProof = true := by\n");
                fprintf(out, "  decide +kernel\n\n");
            }
            fprintf(out, "end C4W7.Certs.%s\n", modName.c_str());
            fclose(out);
        }

        printf("EXPORTED13_MULTI %s : N=%zu (dbl=%zu plan=%zu node=%zu), pairs=%zu, depth=%d shardD=%d shards=%zu workers=%d, avg_proof=%.1f b/st, usedA=[%s], usedB=[%s] -> %s\n",
               modName.c_str(), N, nDouble, nPlan, nInternal, nPair, sDepth, shardD, nShards, nWorkers,
               (double)totalProofBits / N, strA.c_str(), strB.c_str(), subDir.c_str());
        return 0;
    }

    filesystem::create_directories(outDir);
    string leanPath = outDir + "/" + modName + ".lean";
    FILE* out = fopen(leanPath.c_str(), "w");
    if (!out) { perror("out"); return 2; }

    fprintf(out, "import C4W7.Check1213Core\n");
    for (uint16_t t : impA) fprintf(out, "import C4W7.Certs.%s\n", idxA.tables[t].importPath.c_str());
    for (uint16_t t : impB) fprintf(out, "import C4W7.Certs.%s\n", idxB.tables[t].importPath.c_str());
    fprintf(out, "\nnamespace C4W7.Certs.%s\n", modName.c_str());
    fprintf(out, "open C4W7.PackTree C4W7.Check78Core C4W7.Check1213Core\n\n");
    if (!embA.empty()) { emitEmbeddedTable196(out, "embeddedATable", embA); fprintf(out, "\n"); }
    if (!embB.empty()) { emitEmbeddedTable196(out, "embeddedBTable", embB); fprintf(out, "\n"); }

    for (size_t k = 0; k < nShards; k++) {
        fprintf(out, "private noncomputable def sSub_%zu : PTree :=\n  ", k);
        emitPTree(out, sLeaves, shardD, k << shardD);
        fprintf(out, "\nprivate noncomputable def pSub_%zu : PTree :=\n  ", k);
        emitPTree(out, pLeaves, shardD, k << shardD);
        fprintf(out, "\n");
    }
    fprintf(out, "\nnoncomputable def stateTree : PTree :=\n  "); emitTopTreeTo(out, "sSub");
    fprintf(out, "\n\nnoncomputable def proofTree : PTree :=\n  "); emitTopTreeTo(out, "pSub");
    fprintf(out, "\n\nnoncomputable def dag : C13Dag := {\n");
    fprintf(out, "  numNodes := %zu\n  chunkLog := %d\n  stateDepth := %d\n  stateTree := stateTree\n", N, chunkLog, sDepth);
    fprintf(out, "  aTables := [");
    for (size_t i = 0; i < impA.size(); i++) { if (i) fprintf(out, ", "); fprintf(out, "C4W7.Certs.%s.table196", idxA.tables[impA[i]].modName.c_str()); }
    if (!embA.empty()) { if (!impA.empty()) fprintf(out, ", "); fprintf(out, "embeddedATable"); }
    fprintf(out, "]\n  bTables := [");
    for (size_t i = 0; i < impB.size(); i++) { if (i) fprintf(out, ", "); fprintf(out, "C4W7.Certs.%s.table196", idxB.tables[impB[i]].modName.c_str()); }
    if (!embB.empty()) { if (!impB.empty()) fprintf(out, ", "); fprintf(out, "embeddedBTable"); }
    fprintf(out, "]\n}\n\n");

    for (size_t k = 0; k < nShards; k++)
        fprintf(out, "private theorem chk_%zu : checkSubtree13 dag %d %zu sSub_%zu pSub_%zu = true := by decide +kernel\n",
                k, shardD, k, k, k);
    fprintf(out, "\ntheorem all_ok : checkSubtree13 dag %d 0 stateTree proofTree = true :=\n  ", sDepth);
    emitCombine(out, "checkSubtree13", sDepth, 0, shardD, nLeaves);
    fprintf(out, "\n\ntheorem cert_ok : check13All dag proofTree = true := by\n");
    fprintf(out, "  unfold check13All\n");
    fprintf(out, "  have h1 : Nat.ble 1 dag.numNodes = true := by decide\n");
    fprintf(out, "  have h2 : checkSubtree13 dag dag.stateDepth 0 dag.stateTree proofTree = true := all_ok\n");
    fprintf(out, "  rw [h1, h2]; rfl\n\n");

    if (hasOnlyRoot) {
        fprintf(out, "theorem root_ok : checkOnlyRoot13 dag (nat_lit %s) %d (nat_lit %s) = true := by decide +kernel\n\n",
                root175Hex.c_str(), wm, rootProofHex.c_str());
    }
    fprintf(out, "end C4W7.Certs.%s\n", modName.c_str());
    fclose(out);

    printf("EXPORTED13 %s : N=%zu (dbl=%zu plan=%zu node=%zu), pairs=%zu, depth=%d shardD=%d shards=%zu, avg_proof=%.1f b/st -> %s\n",
           inPath, N, nDouble, nPlan, nInternal, nPair, sDepth, shardD, nShards, (double)totalProofBits / N, leanPath.c_str());
    return 0;
}
} // namespace S13

int main(int ac, char** av) {
    if (ac < 4) {
        fprintf(stderr, "usage: c4e1213_export <in.c4e> <out_dir> <ModName> [--chunk-log N] [--shard-d N] [--workers K] [--save-index PATH] [--dry-run] [A=<idx> ...] [B=<idx> ...]\n");
        return 2;
    }
    const char* inPath = av[1];
    string outDir = av[2];
    string modName = av[3];
    int chunkLog = 4, shardD = 4, maxWorkers = 0;
    string saveIdx;
    bool dryRun = false, subdagPair = false, embedOthers = false;
    unordered_set<string> importMods;
    LooseIndex idxA, idxB;
    for (int i = 4; i < ac; i++) {
        if (!strcmp(av[i], "--chunk-log") && i + 1 < ac) chunkLog = atoi(av[++i]);
        else if (!strcmp(av[i], "--shard-d") && i + 1 < ac) shardD = atoi(av[++i]);
        else if (!strcmp(av[i], "--workers") && i + 1 < ac) maxWorkers = atoi(av[++i]);
        else if (!strcmp(av[i], "--save-index") && i + 1 < ac) saveIdx = av[++i];
        else if (!strcmp(av[i], "--dry-run")) dryRun = true;
        else if (!strcmp(av[i], "--subdag-pair")) subdagPair = true;
        else if (!strcmp(av[i], "--embed-others")) embedOthers = true;
        else if (!strcmp(av[i], "--import-mod") && i + 1 < ac) importMods.insert(av[++i]);
        else if (!strncmp(av[i], "A=", 2)) idxA.loadFile(av[i] + 2);
        else if (!strncmp(av[i], "B=", 2)) idxB.loadFile(av[i] + 2);
        else { fprintf(stderr, "unknown arg: %s\n", av[i]); return 2; }
    }

    FILE* f = fopen(inPath, "rb");
    if (!f) { perror("open"); return 2; }
    fseek(f, 0, SEEK_END); D.resize(ftell(f)); rewind(f);
    if (fread(D.data(), 1, D.size(), f) != D.size()) return 2;
    fclose(f);

    if (rd() != 'C' || rd() != '4' || rd() != 'E') fail("header");
    int kind = rd();
    if (kind == 'B' || kind == 'D')
        return S12::run(kind, inPath, outDir, modName, chunkLog, shardD, maxWorkers, saveIdx, dryRun, embedOthers, importMods, idxB);
    if (kind == 'F')
        return S13::run(inPath, outDir, modName, chunkLog, shardD, maxWorkers, dryRun, subdagPair, embedOthers, importMods, idxA, idxB);
    fail("kind must be B/D/F");
    return 1;
}
