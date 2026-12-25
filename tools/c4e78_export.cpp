// Topological Streamed PackTree + Explicit Witness Exporter for check7 (C4E6/C4EC) and check8 (C4E7)
// Targets C4W7.Check78Core: 196-bit stateTree, variable-bit proofTree, zero blackCells loops in Lean,
// O(1) realFourLit / checkAt3 witnesses, automatic sanitization (only==255 states in stateTree).
#include <cstdio>
#include <cstdlib>
#include <cstring>
#include <cstdint>
#include <vector>
#include <string>
#include <algorithm>
#include <unordered_map>
#include <filesystem>
#include <sstream>
#include <iomanip>
using namespace std;

typedef unsigned __int128 Set;
static int T = 0, R = 0;
static bool HAS_FREE = false;
static const int W17 = 18;
static inline Set cell(int c, int r) { return (Set)1 << (c * W17 + r); }
struct Line { Set s; bool vert, low, upper; };
static vector<Line> LINES;
static vector<uint8_t> D;
static size_t pos = 0;
static void fail(const char* m) { fprintf(stderr, "EXPORT78 REJECTED at byte %zu: %s\n", pos, m); exit(1); }
static uint8_t rd() { if (pos >= D.size()) fail("stream ends early"); return D[pos++]; }

enum { OPEN = 0, CLOSED = 1, FLIPPED = 2, SEALED = 3 };
struct State { Set B, W, X; int h[7], f[7], mix[7]; };
struct Key {
    uint64_t a, b, c, d;
    bool operator==(const Key& o) const { return a == o.a && b == o.b && c == o.c && d == o.d; }
};
struct KH {
    size_t operator()(const Key& k) const {
        uint64_t x = k.a * 0x9E3779B97F4A7C15ull ^ (k.b + 0x7F4A7C15) * 0xC2B2AE3D27D4EB4Full
                   ^ k.c * 0x165667B19E3779F9ull ^ (k.d + 77) * 0xD6E8FEB86659FD93ull;
        x ^= x >> 29; x *= 0xBF58476D1CE4E5B9ull; return x ^ (x >> 32);
    }
};
static Key keyOf(const State& s) {
    Key k{0, 0, 0, 0};
    const Set M = ((Set)1 << W17) - 1;
    for (int i = 0; i < 7; i++) {
        uint64_t v = (uint64_t)((s.B >> (W17 * i)) & M);
        if (i < 3) k.a = k.a << W17 | v;
        else if (i < 6) k.b = k.b << W17 | v;
        else k.c = v;
    }
    for (int i = 0; i < 7; i++) k.d = k.d << 9 | (uint64_t)(s.h[i] * 16 + s.f[i] * 4 + s.mix[i]);
    return k;
}
static State mirrored(const State& s) {
    const Set M = ((Set)1 << W17) - 1;
    State t = s; t.B = t.W = t.X = 0;
    for (int c = 0; c < 7; c++) {
        t.X |= ((s.X >> (W17 * c)) & M) << (W17 * (6 - c));
        t.mix[6 - c] = s.mix[c];
        t.B |= ((s.B >> (W17 * c)) & M) << (W17 * (6 - c));
        t.W |= ((s.W >> (W17 * c)) & M) << (W17 * (6 - c));
        t.h[6 - c] = s.h[c]; t.f[6 - c] = s.f[c];
    }
    return t;
}
static bool less_(const Key& x, const Key& y) {
    return x.a != y.a ? x.a < y.a : x.b != y.b ? x.b < y.b : x.c != y.c ? x.c < y.c : x.d < y.d;
}
static Key canonKey(const State& s) { return min(keyOf(s), keyOf(mirrored(s)), less_); }

static bool twoBlack(const State& s, int c) { return (s.B & cell(c, R)) && (s.B & cell(c, R + 1)); }
static Set earlyMask(const State& s) {
    if (!HAS_FREE) return 0;
    Set e = 0; for (int c = 0; c < 7; c++) if (s.h[c] == R + 2 && twoBlack(s, c)) e |= cell(c, R + 1);
    return e;
}
static Set twoBlackUpperW(const State& s) {
    if (!HAS_FREE) return 0;
    Set w = 0; for (int c = 0; c < 7; c++) if (twoBlack(s, c)) w |= cell(c, R);
    return w;
}
static bool realFour(Set x) { for (auto& l : LINES) if ((x & l.s) == l.s) return true; return false; }
static bool realFourState(const State& s) {
    if (!HAS_FREE) return realFour(s.B);
    Set e = earlyMask(s);
    if (!e) return realFour(s.B);
    for (auto& l : LINES) if ((s.B & l.s) == l.s && (l.low || (l.s & e) == 0)) return true;
    return false;
}
static bool can(Set P, Set V, Set C) {
    for (auto& l : LINES) { Set t = l.vert ? V : P; if ((t & l.s) == l.s && (l.vert || (C & l.s) != l.s)) return true; }
    return false;
}
static bool canUpperExtra(Set P, Set tbW, Set C) {
    if (!HAS_FREE || !tbW) return false;
    Set Pu = P | tbW, Cu = C | tbW;
    for (auto& l : LINES) if (!l.vert && l.upper && (Pu & l.s) == l.s && (Cu & l.s) != l.s) return true;
    return false;
}
static bool flat(Set P, Set C) {
    for (auto& l : LINES) if (!l.vert && (P & l.s) == l.s && (C & l.s) != l.s) return true;
    return false;
}
static bool inBlock(const State& s, int c) {
    if (s.f[c] != OPEN) return false;
    if (s.h[c] == R) return true;
    if (s.h[c] == R + 1 && ((s.B | s.X) & cell(c, R))) return true;
    if (HAS_FREE && s.h[c] == R + 2 && ((s.X & cell(c, R + 1)) || twoBlack(s, c))) return true;
    return false;
}
static bool answered(const State& s, int c) { return s.f[c] != OPEN || s.h[c] >= T || inBlock(s, c); }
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
    Set low = 0, top = 0, passed = 0, early = 0, mid = 0;
    for (int c = 0; c < 7; c++) {
        bool out = s.h[c] >= R + 5; int m = s.mix[c];
        if (out) for (int r = R; r < R + 4; r++) if (!(HAS_FREE && r == R && twoBlack(s, c))) passed |= cell(c, r);
        if (HAS_FREE && s.h[c] == R + 2 && twoBlack(s, c)) { early |= cell(c, R + 1); any = true; }
        if (m == 1 || m == 3) low |= cell(c, R + 1);
        if (m == 2) low |= cell(c, R) | cell(c, R + 2);
        if (out && m == 1) top |= cell(c, R + 2);
        if (out && m >= 2) top |= cell(c, R + 3);
    }
    k.all = k.now = completes(s.B & ~early);
    k.low = completes((s.B & lower) | low) & lower;
    if (any) {
        for (int c = 0; c < 7; c++) {
            if (s.mix[c] == 1 || (HAS_FREE && s.mix[c] == 2))
                mid |= completes((s.B & passed) | cell(c, R + 2) | (s.mix[c] == 2 ? cell(c, R + 3) : (Set)0)) & blk;
        }
        Set up = completes((s.B & ~early & rowsFrom(R + 1, T)) | top);
        k.now |= k.low | (up & ~blk);
        k.all |= k.low | mid | up;
    }
    occ |= x; k.all &= ~occ; k.low &= ~occ; k.now &= ~occ;
    return k;
}

struct CellWit {
    uint8_t src; // 0=B_now, 1=B_low, 2=B_up, 3..9=B_mid[src-3]
    uint8_t dir; // 0..3
    uint8_t off; // 0..3
};
static bool findDirOff(Set M, int c, int r, uint8_t& outDir, uint8_t& outOff) {
    static const int DC[4] = {0, 1, 1, 1};
    static const int DR[4] = {1, 0, 1, -1};
    for (int dir = 0; dir < 4; dir++) {
        for (int off = 0; off < 4; off++) {
            int c0 = c - off * DC[dir], r0 = r - off * DR[dir];
            int c3 = c0 + 3 * DC[dir], r3 = r0 + 3 * DR[dir];
            if (c0 < 0 || c3 >= 7 || r0 < 0 || r0 >= T || r3 < 0 || r3 >= T) continue;
            bool ok = true;
            for (int k = 0; k < 4; k++) {
                if (k == off) continue;
                if (!(M & cell(c0 + k * DC[dir], r0 + k * DR[dir]))) { ok = false; break; }
            }
            if (ok) { outDir = (uint8_t)dir; outOff = (uint8_t)off; return true; }
        }
    }
    return false;
}
static CellWit extractCellWit(const State& s, int c, int r, bool needNow) {
    Set early = earlyMask(s);
    Set bNow = s.B & ~early;
    if (realFour(bNow | cell(c, r))) return CellWit{0, 0, 0};

    const Set lower = rowsFrom(0, R + 4);
    Set low = 0, top = 0, passed = 0;
    bool any = (early != 0);
    for (int cc = 0; cc < 7; cc++) {
        if (s.mix[cc]) any = true;
        bool out = s.h[cc] >= R + 5; int m = s.mix[cc];
        if (out) for (int rr = R; rr < R + 4; rr++) if (!(HAS_FREE && rr == R && twoBlack(s, cc))) passed |= cell(cc, rr);
        if (m == 1 || m == 3) low |= cell(cc, R + 1);
        if (m == 2) low |= cell(cc, R) | cell(cc, R + 2);
        if (out && m == 1) top |= cell(cc, R + 2);
        if (out && m >= 2) top |= cell(cc, R + 3);
    }
    uint8_t dir = 0, off = 0;
    if (r < R + 4) {
        Set bLow = (s.B & lower) | low;
        if (findDirOff(bLow, c, r, dir, off)) return CellWit{1, dir, off};
    }
    if (any && (!needNow || r < R || r >= R + 4)) {
        Set bUp = (bNow & rowsFrom(R + 1, T)) | top;
        if (findDirOff(bUp, c, r, dir, off)) return CellWit{2, dir, off};
    }
    if (!needNow && any && r >= R && r < R + 4) {
        for (int mc = 0; mc < 7; mc++) {
            if (s.mix[mc] == 1 || (HAS_FREE && s.mix[mc] == 2)) {
                Set bMid = (s.B & passed) | cell(mc, R + 2) | (s.mix[mc] == 2 ? cell(mc, R + 3) : (Set)0);
                if (findDirOff(bMid, c, r, dir, off)) return CellWit{(uint8_t)(3 + mc), dir, off};
            }
        }
    }
    fail("internal error: cannot extract CellWit");
    return CellWit{0, 0, 0};
}

static int poison(const State& s, Set bc, int c) {
    if (!live(s, c)) return 99;
    for (int y = s.h[c] + 1; y < T; y += 2) if (bc & cell(c, y)) return y;
    return 99;
}
static Set own(const State& s, const Cells& k, int c, bool final) {
    if (s.f[c] == CLOSED) return 0;
    if (s.f[c] == FLIPPED) return above(s, c, 1, T - 1);
    int any = poison(s, k.all, c), low = any < R + 4 ? poison(s, k.low, c) : any;
    Set p = above(s, c, 2, min(low, min(R + 4, T)));
    if (any >= R + 4 && !(inBlock(s, c) && !final)) p |= above(s, c, 2, min(any, T));
    if (live(s, c) && oddCol(s, c)) p &= ~cell(c, T - 1);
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
    int h = s.h[c];
    target = (h == R + 1) ? R + 5 : R + 4;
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
static bool tempo(unsigned both, unsigned bo, Set P0, Set V0, const Set* U, Set C, Set tbW, const State& s) {
    for (int w = 0; w < 7; w++) if (both >> w & 1) {
        unsigned rest = both & ~(1u << w); bool ok = false; Set P = P0, V = V0;
        if (oddCol(s, w)) { P |= cell(w, T - 1); if (s.h[w] == T - 1) V |= cell(w, T - 1); }
        if (can(P, V, C) || canUpperExtra(P, tbW, C)) return false;
        if (canUp(P, UP | (UP ? tbW : (Set)0), C)) return false;
        for (int f = 0; f < 7 && !ok; f++) if ((rest | bo) >> f & 1) {
            Set Q = P | U[f];
            const Set sv = UP;
            UP |= RowR[f];
            if (!flat(Q, C) && !canUpperExtra(Q, tbW, C) && !canUp(Q, UP | (UP ? tbW : (Set)0), C) &&
                tempo(rest & ~(1u << f), bo & ~(1u << f), Q, V, U, C, tbW, s)) ok = true;
            UP = sv;
        }
        if (!ok) return false;
    }
    return true;
}
struct PlanWit { uint8_t mode, m, y; CellWit cw; };
static bool findPlanWit(const State& s, const Cells& k, PlanWit& out) {
    const Set bc = k.all, tbW = twoBlackUpperW(s);
    UP = 0; for (int c = 0; c < 7; c++) RowR[c] = 0;
    Set ow[7], U[7]; unsigned odd = 0, frz = 0;
    for (int c = 0; c < 7; c++) {
        ow[c] = own(s, k, c, true); U[c] = above(s, c, 1, T - 1);
        if (live(s, c) && oddCol(s, c)) { odd |= 1u << c; if (poison(s, bc, c) < 99) frz |= 1u << c; }
    }
    Set P = s.W | s.X, V = s.W, C = coveredCells(s);
    for (int c = 0; c < 7; c++) { P |= ow[c]; V |= ow[c] & nextCell(s, c); }
    if (frz && !can(P, V, C) && !canUpperExtra(P, tbW, C)) {
        for (int m = 0; m < 7; m++) if (frz >> m & 1) {
            if (tempo(odd & ~frz, frz & ~(1u << m), P, V, U, C, tbW, s)) {
                out = PlanWit{0, (uint8_t)m, 0, CellWit{0, 0, 0}};
                return true;
            }
        }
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
        if (can(Q, VV, C2) || canUpperExtra(Q, tbW, C2)) continue;
        Set U2[7]; memcpy(U2, U, sizeof U); U2[m] = Um;
        UP = 0;
        for (int c = 0; c < 7; c++) {
            RowR[c] = (y == R + 4 && c != m && s.h[c] == R + 1 && (s.B & cell(c, R))) ? cell(c, R) : (Set)0;
            if (s.f[c] == FLIPPED) UP |= RowR[c];
        }
        if (canUp(Q, UP | (UP ? tbW : (Set)0), C2)) { gPlanUpReject++; continue; }
        if (tempo((odd & ~frz) | (1u << m), frz, Q, VV, U2, C2, tbW, s)) {
            out = PlanWit{1, (uint8_t)m, (uint8_t)y, extractCellWit(s, m, y, true)};
            return true;
        } else if (y == R + 4) {
            // Check whether old (UP=0) would have passed, to measure exact plan switches
            Set svUP = UP, svRow[7]; memcpy(svRow, RowR, sizeof RowR);
            UP = 0; memset(RowR, 0, sizeof RowR);
            if (tempo((odd & ~frz) | (1u << m), frz, Q, VV, U2, C2, tbW, s)) gPlanUpReject++;
            UP = svUP; memcpy(RowR, svRow, sizeof RowR);
        }
    }
    return false;
}

static void drop(State& s, int c, int who) { if (s.h[c] >= T) fail("column overflow"); (who ? s.W : s.B) |= cell(c, s.h[c]); s.h[c]++; }
static void climb(State& t, int c, int last) {
    int h = t.h[c];
    for (int r = h; r <= last; r++) {
        if (t.mix[c] && r < R + 4) { t.X |= cell(c, r); t.h[c]++; }
        else drop(t, c, (r - h) % 2 ? 0 : 1);
    }
}

static void checkXInvariant(const State& s) {
    for (int c = 0; c < 7; c++) {
        Set expX = 0, occ = 0;
        for (int r = 0; r < s.h[c]; r++) occ |= cell(c, r);
        if (s.mix[c]) {
            if (s.h[c] <= R) fail("X invariant: mix > 0 with h <= R");
            for (int r = R; r < min(s.h[c], R + 4); r++) expX |= cell(c, r);
        }
        Set colM = (((Set)1 << W17) - 1) << (W17 * c);
        if ((s.X & colM) != expX) fail("X invariant violated!");
        if ((s.B & expX) || (s.W & expX)) fail("B/W overlaps X!");
        if (((s.B | s.W | s.X) & colM) != occ) fail("B|W|X != occ!");
        if ((s.B & s.W & colM) != 0) fail("B & W != 0!");
    }
}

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
    void pushRaw196(const uint64_t s[4]) {
        push(s[0], 64); push(s[1], 64); push(s[2], 64); push(s[3], 4);
    }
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
static State196 packState196(const State& s) {
    BitStream bs;
    const Set M = ((Set)1 << W17) - 1;
    for (int c = 0; c < 7; c++) bs.push((uint64_t)((s.B >> (W17 * c)) & M), 19);
    for (int c = 0; c < 7; c++) bs.push((uint64_t)(s.h[c] | (s.f[c] << 5) | (s.mix[c] << 7)), 9);
    while (bs.w.size() < 4) bs.w.push_back(0);
    return State196{{bs.w[0], bs.w[1], bs.w[2], bs.w[3]}};
}
static string hex196(const State196& s) {
    BitStream bs; bs.pushRaw196(s.w); return bs.toHex();
}

struct PoisonColWit {
    uint8_t pyAll;
    CellWit witAll;
    uint8_t pyLow;
    uint8_t srcL, dirL, offL; // only used if pyAll > 0 && pyAll < R+4 && witAll.src != 1 && pyLow > 0
};
struct RawChildRef {
    Key canon;
    State196 s196;
};
struct RawAction {
    int c;
    uint8_t r;      // 0..27 or 31=imm
    uint8_t seal;
    uint8_t immCol;
    CellWit immWit;
    vector<RawChildRef> children; // 1 for r<14, 1..3 for late/free (only non-realFour branches!)
};
struct RawNode {
    State s;
    State196 s196;
    uint8_t tag; // 0=double, 1=plan, 2=node
    bool sym;
    bool hasPy, hasExtPy;
    PoisonColWit pw[7];
    // double
    uint8_t c1, c2; CellWit dw1, dw2;
    // plan
    PlanWit planW;
    // internal
    vector<RawAction> actions;
};

static unordered_map<Key, uint32_t, KH> rawMap;
static vector<RawNode> rawNodes;

static void fillPoisons(const State& s, const Cells& k, bool includeOpen, RawNode& rn) {
    rn.hasPy = false; rn.hasExtPy = false;
    Set lower = rowsFrom(0, R + 4);
    Set bLower = s.B & lower;
    Set lowBits = 0;
    for (int cc = 0; cc < 7; cc++) {
        int m = s.mix[cc];
        if (m == 1 || m == 3) lowBits |= cell(cc, R + 1);
        if (m == 2) lowBits |= cell(cc, R) | cell(cc, R + 2);
    }
    Set bLowFull = bLower | lowBits;
    for (int c = 0; c < 7; c++) {
        rn.pw[c] = PoisonColWit{0, CellWit{0, 0, 0}, 0, 0, 0, 0};
        if (!includeOpen && !answered(s, c)) continue;
        int pa = poison(s, k.all, c);
        if (pa >= 99) continue;
        rn.hasPy = true;
        rn.pw[c].pyAll = (uint8_t)pa;
        rn.pw[c].witAll = extractCellWit(s, c, pa, false);
        if (rn.pw[c].witAll.src != 0) rn.hasExtPy = true;
        if (pa < R + 4) {
            if (rn.pw[c].witAll.src == 1) {
                rn.pw[c].pyLow = (uint8_t)pa;
            } else {
                int pl = poison(s, k.low, c);
                if (pl < 99) {
                    rn.pw[c].pyLow = (uint8_t)pl;
                    if (realFour(bLower | cell(c, pl))) {
                        rn.pw[c].srcL = 0;
                    } else {
                        rn.pw[c].srcL = 1;
                        if (!findDirOff(bLowFull, c, pl, rn.pw[c].dirL, rn.pw[c].offL))
                            fail("cannot find low poison witness");
                    }
                    if (pl != pa || rn.pw[c].srcL != 0) rn.hasExtPy = true;
                } else {
                    rn.pw[c].pyLow = 0;
                    rn.hasExtPy = true;
                }
            }
        } else {
            rn.pw[c].pyLow = (uint8_t)pa;
        }
    }
}

static RawAction parseReplyAction(const State& s, int c, int kind, int target, vector<State>& nextStates) {
    State t = s; int fresh = -1;
    if (kind == 0) { drop(t, c, 1); if (t.h[c] == R) fresh = c; }
    else if (kind == 1) { climb(t, c, T - 1); t.f[c] = CLOSED; }
    else { climb(t, c, target); }
    checkXInvariant(t);
    bool open[7]; Set b2 = blackCells(t).now; int immCol = -1;
    for (int d = 0; d < 7; d++) {
        open[d] = t.f[d] == OPEN && t.h[d] < T && (!inBlock(t, d) || d == fresh);
        if (open[d] && (b2 & cell(d, t.h[d]))) { if (immCol < 0) immCol = d; }
    }
    if (realFourState(t)) fail("black four inside the block was not noticed");
    RawAction ra; ra.c = c; ra.seal = 0; ra.immCol = 0;
    if (immCol >= 0) {
        ra.r = 31; ra.immCol = (uint8_t)immCol;
        ra.immWit = extractCellWit(t, immCol, t.h[immCol], true);
        return ra;
    }
    int r = rd(), m = rd();
    ra.r = (uint8_t)r; ra.seal = (uint8_t)m;
    int late = -1, free_ = -1;
    if (r < 7) { if (!open[r]) fail("reply not open"); drop(t, r, 0); }
    else if (r < 14) {
        int d = r - 7;
        if (open[d] || !live(t, d) || !oddCol(t, d) || !(t.f[d] == SEALED || inBlock(t, d))) fail("illegal tempo");
        t.f[d] = FLIPPED;
    } else if (r < 21) {
        int d = r - 14;
        if (open[d] || !inBlock(t, d) || t.h[d] != R || t.mix[d]) fail("illegal late entry");
        late = d;
    } else if (HAS_FREE && r < 28) {
        int d = r - 21;
        if (open[d] || !inBlock(t, d) || t.h[d] != R + 1) fail("illegal free move in block");
        free_ = d;
    } else fail("bad reply code");
    for (int d = 0; d < 7; d++) if (m >> d & 1) { if (t.f[d] != OPEN) fail("seal twice"); t.f[d] = SEALED; }

    auto addBranch = [&](const State& p) {
        checkXInvariant(p);
        ra.children.push_back(RawChildRef{canonKey(p), packState196(p)});
        nextStates.push_back(p);
    };
    if (free_ >= 0) {
        int d = free_; State p = t;
        if (!t.mix[d]) { drop(p, d, 0); if (!realFourState(p)) addBranch(p); }
        p = t; climb(p, d, R + 4); drop(p, d, 0); if (!realFourState(p)) addBranch(p);
        p = t; p.B &= ~cell(d, R); p.X |= cell(d, R) | cell(d, R + 1); p.h[d] = R + 2; p.mix[d] |= 2;
        addBranch(p);
        return ra;
    }
    if (late < 0) { addBranch(t); return ra; }
    State p = t; drop(p, late, 0); if (!realFourState(p)) addBranch(p);
    p = t; climb(p, late, R + 3); drop(p, late, 0); if (!realFourState(p)) addBranch(p);
    p = t; p.X |= cell(late, R); p.h[late]++; p.mix[late] = 1;
    addBranch(p);
    return ra;
}

static void checkStateValid(const State& s, Cells& k, int thrCols[7], int& thr) {
    checkXInvariant(s);
    for (int c = 0; c < 7; c++) {
        if (s.f[c] == CLOSED && s.h[c] != T) fail("closed col not full");
        if (s.f[c] == FLIPPED && s.h[c] % 2 == 0) fail("flip of even col");
        if (s.f[c] == OPEN && s.h[c] > R + 1 && s.h[c] <= R + 4 && !inBlock(s, c)) fail("pos inside block");
        if (s.f[c] == OPEN && s.h[c] == R + 1 && !((s.B | s.X) & cell(c, R))) fail("White at block start");
    }
    k = blackCells(s);
    Set bc = k.all, WP = s.W | s.X, WV = s.W, CV = coveredCells(s), tbW = twoBlackUpperW(s);
    for (int c = 0; c < 7; c++) if (answered(s, c)) { Set o = own(s, k, c, false); WP |= o; WV |= o & nextCell(s, c); }
    if (realFourState(s)) fail("black already has four");
    if (can(WP, WV, CV) || canUpperExtra(WP, tbW, CV)) fail("white wins in answered");
    thr = 0;
    for (int c = 0; c < 7; c++) {
        int g;
        if (!answered(s, c)) {
            Set x = cell(c, s.h[c]);
            if (can(WP | x, WV | x, CV) || canUpperExtra(WP | x, tbW, CV)) fail("white wins at once");
            if (k.now & x) thrCols[thr++] = c;
        } else if (canLeave(s, bc, c, g)) {
            if (can(WP | cell(c, g), WV, CV) || canUpperExtra(WP | cell(c, g), tbW, CV)) fail("white wins leaving block");
        }
    }
    for (int c = 0; c < 7; c++)
        if (s.f[c] == SEALED && live(s, c) && oddCol(s, c) && poison(s, bc, c) == 99 &&
            (can(WP | cell(c, T - 1), WV | (s.h[c] == T - 1 ? cell(c, T - 1) : (Set)0), CV) ||
             canUpperExtra(WP | cell(c, T - 1), tbW, CV)))
            fail("white wins top of odd col");
}

static uint32_t parseVisit(const State& s) {
    Key ck = canonKey(s);
    auto it = rawMap.find(ck);
    if (it != rawMap.end()) return it->second;
    uint32_t myRaw = (uint32_t)rawNodes.size();
    rawMap[ck] = myRaw;
    rawNodes.push_back(RawNode{});
    rawNodes[myRaw].s = s;
    rawNodes[myRaw].s196 = packState196(s);

    Cells k; int thrCols[7], thr = 0;
    checkStateValid(s, k, thrCols, thr);
    Set bc = k.all;

    uint8_t tag = rd();
    if (tag == 'L') {
        if (thr >= 2) {
            rawNodes[myRaw].tag = 0; rawNodes[myRaw].sym = false;
            fillPoisons(s, k, false, rawNodes[myRaw]);
            rawNodes[myRaw].c1 = (uint8_t)thrCols[0];
            rawNodes[myRaw].c2 = (uint8_t)thrCols[1];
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

    int acts = 0;
    vector<State> nextStates;
    vector<RawAction> actsVec;
    for (int a = 0; a < 21; a++) {
        int c = a % 7, kind = a / 7, target = 0; bool legal;
        if (kind == 0) legal = !answered(s, c);
        else if (kind == 1) legal = s.f[c] == SEALED && live(s, c) && oddCol(s, c) && poison(s, bc, c) == 99;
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
    vector<FinalChild> children;
};
struct FinalNode {
    State s;
    State196 s196;
    uint8_t tag;
    bool sym, hasPy, hasExtPy;
    PoisonColWit pw[7];
    uint8_t c1, c2; CellWit dw1, dw2;
    PlanWit planW;
    vector<FinalAction> actions;
};
static vector<int> rawMark;
static vector<uint32_t> rawToTopo;
static vector<FinalNode> topoNodes;

// Iterative post-order DFS (stack-safe on multi-million-node DAGs)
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
            if (fr.chIdx < act.children.size()) {
                uint32_t vRaw = rawMap.at(act.children[fr.chIdx++].canon);
                if (rawMark[vRaw] == 0) {
                    rawMark[vRaw] = 1;
                    st.push_back({vRaw, 0, 0});
                } else if (rawMark[vRaw] == 1) {
                    fprintf(stderr, "CYCLE DETECTED in check78!\n"); exit(1);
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
                FinalAction fa{act.r, act.seal, act.immCol, act.immWit, {}};
                for (const auto& ch : act.children) {
                    uint32_t vRaw = rawMap.at(ch.canon);
                    uint32_t vTopo = rawToTopo[vRaw];
                    bool mir = false;
                    if (!(topoNodes[vTopo].s196 == ch.s196)) {
                        if (!(packState196(mirrored(rawNodes[vRaw].s)) == ch.s196)) {
                            fprintf(stderr, "INTERNAL ERROR: child196 mismatch!\n"); exit(1);
                        }
                        mir = true;
                    }
                    fa.children.push_back(FinalChild{mir, vTopo});
                }
                fn.actions.push_back(std::move(fa));
            }
        }
        uint32_t myTopo = (uint32_t)topoNodes.size();
        for (const auto& fa : fn.actions)
            for (const auto& ch : fa.children)
                if (ch.childIdx >= myTopo) { fprintf(stderr, "TOPO ORDER VIOLATED!\n"); exit(1); }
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
static void pushAction(BitStream& pbs, const FinalAction& fa) {
    pbs.push(fa.r, 5);
    if (fa.r == 31) {
        pbs.push(fa.immCol, 3);
        pushCellWit(pbs, fa.immWit, true);
    } else {
        pbs.push(fa.seal, 7);
        for (const auto& ch : fa.children) {
            pbs.push(ch.mir ? 1 : 0, 1);
            pbs.push(ch.childIdx, 26);
        }
    }
}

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
static void emitCombine(FILE* out, int depth, size_t pref, int shardD, size_t nLeaves) {
    size_t firstLeaf = pref << depth;
    if (firstLeaf >= nLeaves) { fputs("checkSubtree78_empty", out); return; }
    if (depth == shardD) { fprintf(out, "chk_%zu", pref); return; }
    fputs("(checkSubtree78_node ", out);
    emitCombine(out, depth - 1, pref * 2, shardD, nLeaves);
    fputc(' ', out);
    emitCombine(out, depth - 1, pref * 2 + 1, shardD, nLeaves);
    fputc(')', out);
}

int main(int ac, char** av) {
    if (ac < 4) {
        fprintf(stderr, "usage: c4e78_export <in.c4e> <out_dir> <ModName> [--chunk-log N] [--shard-d N] [--workers K] [--save-index PATH] [--dry-run]\n");
        return 2;
    }
    const char* inPath = av[1];
    string outDir = av[2];
    string modName = av[3];
    int chunkLog = 4, shardD = 4, maxWorkers = 0; // maxWorkers > 0 enables multi-file Data/W00..W{K-1}/Cert layout
    string saveIdx;
    bool dryRun = false;
    bool subdagFree = false;
    for (int i = 4; i < ac; i++) {
        if (!strcmp(av[i], "--chunk-log") && i + 1 < ac) chunkLog = atoi(av[++i]);
        else if (!strcmp(av[i], "--shard-d") && i + 1 < ac) shardD = atoi(av[++i]);
        else if (!strcmp(av[i], "--workers") && i + 1 < ac) maxWorkers = atoi(av[++i]);
        else if (!strcmp(av[i], "--save-index") && i + 1 < ac) saveIdx = av[++i];
        else if (!strcmp(av[i], "--dry-run")) dryRun = true;
        else if (!strcmp(av[i], "--subdag-free")) subdagFree = true;
        else { fprintf(stderr, "unknown arg: %s\n", av[i]); return 2; }
    }

    FILE* f = fopen(inPath, "rb");
    if (!f) { perror("open"); return 2; }
    fseek(f, 0, SEEK_END); D.resize(ftell(f)); rewind(f);
    if (fread(D.data(), 1, D.size(), f) != D.size()) return 2;
    fclose(f);

    if (rd() != 'C' || rd() != '4' || rd() != 'E') fail("header");
    int kind = rd();
    if (kind != '6' && kind != 'C' && kind != '7') fail("kind must be 6/C/7");
    HAS_FREE = (kind == '7');
    int cap[7]; for (int c = 0; c < 7; c++) cap[c] = rd();
    T = rd();
    int n0 = 0, so = 0, fi = T;
    if (kind == '6' || kind == '7') { n0 = rd(); so = rd(); fi = rd(); }
    R = rd();
    for (int c = 0; c < 7; c++) if (cap[c] != T) fail("caps");
    if (n0 || so || fi != T) fail("mode");
    if (T % 2 || T > 18 || R % 2 || R < 2 || R + 4 >= T) fail("block");

    for (int c = 0; c < 7; c++) for (int r = 0; r < T; r++) for (int k = 0; k < 4; k++) {
        int dc = k ? 1 : 0, dr = k == 0 ? 1 : k == 1 ? 0 : k == 2 ? 1 : -1;
        int ec = c + 3 * dc, er = r + 3 * dr;
        if (ec > 6 || er < 0 || er >= T) continue;
        Line l; l.s = 0; l.vert = (k == 0); l.low = max(r, er) < R + 4; l.upper = min(r, er) >= R;
        for (int i = 0; i < 4; i++) l.s |= cell(c + i * dc, r + i * dr);
        LINES.push_back(l);
    }

    rawMap.reserve(1 << 20);
    bool hasOnlyRoot = false;
    State onlyRootState{};
    int onlyWm = 255;
    RawAction onlyRootAct{};
    vector<pair<State196, uint32_t>> rootRefs; // (expected s196, rawIdx)

    if (kind == 'C') {
        while (rd()) {
            State x; memset(&x, 0, sizeof x);
            for (int c = 0; c < 7; c++) {
                int hh = rd(), lo = rd(), hi = rd(), fl = rd(), mi = rd(), m = lo | (hi << 8);
                if (hh > T || fl > 3 || mi > 1) fail("position in list");
                x.h[c] = hh; x.f[c] = fl; x.mix[c] = mi;
                for (int r = 0; r < hh; r++) {
                    if (mi && r >= R && r < R + 4) x.X |= cell(c, r);
                    else if (m >> r & 1) x.B |= cell(c, r);
                    else x.W |= cell(c, r);
                }
                if (mi && hh <= R) fail("list mix <= R");
                if (hh > R + 1 && !mi)
                    for (int r = R; r < min(hh, R + 4); r++)
                        if (((x.B & cell(c, r)) != 0) != ((r - R) % 2 == ((x.B & cell(c, R)) ? 0 : 1)))
                            fail("list block pattern");
            }
            if (realFour(x.B) || realFour(x.W)) fail("list pos over");
            uint32_t ridx = parseVisit(x);
            rootRefs.push_back({packState196(x), ridx});
        }
    } else {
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
        else { if (n % 2) fail("Black must move"); if (b > 6 || (s.h[b] >= R && s.h[b] <= R + 4)) fail("first move"); drop(s, b, 0); }
        if (wm != 255) {
            if (wm >= 7) fail("expected wm < 7");
            Cells k; int thrCols[7], thr = 0;
            checkStateValid(s, k, thrCols, thr);
            if (answered(s, wm)) fail("wm action not open");
            hasOnlyRoot = true; onlyRootState = s; onlyWm = wm;
            vector<State> nextStates;
            onlyRootAct = parseReplyAction(s, wm, 0, 0, nextStates);
            for (const State& nt : nextStates) parseVisit(nt);
        } else {
            uint32_t ridx = parseVisit(s);
            rootRefs.push_back({packState196(s), ridx});
        }
    }
    if (pos != D.size()) fail("extra bytes");

    rawMark.assign(rawNodes.size(), 0);
    rawToTopo.assign(rawNodes.size(), 0);
    topoNodes.reserve(rawNodes.size());
    if (subdagFree) {
        // Export the smallest closed sub-DAG containing a free-move-in-block action (r in 21..27)
        vector<uint32_t> freeRoots;
        for (uint32_t u = 0; u < rawNodes.size(); u++) {
            if (rawNodes[u].tag != 2) continue;
            for (const auto& a : rawNodes[u].actions)
                if (a.r >= 21 && a.r < 28) { freeRoots.push_back(u); break; }
        }
        if (freeRoots.empty()) fail("no free-move node found");
        // Pick first 3 free-move nodes with smallest subtree by running topoDfs on a few candidates
        size_t bestSz = (size_t)-1; uint32_t bestU = freeRoots[0];
        for (size_t k = 0; k < min(freeRoots.size(), (size_t)32); k++) {
            rawMark.assign(rawNodes.size(), 0);
            topoNodes.clear();
            topoDfs(freeRoots[k]);
            if (topoNodes.size() < bestSz) { bestSz = topoNodes.size(); bestU = freeRoots[k]; }
        }
        rawMark.assign(rawNodes.size(), 0);
        rawToTopo.assign(rawNodes.size(), 0);
        topoNodes.clear();
        uint32_t rTopo = topoDfs(bestU);
        hasOnlyRoot = false;
        rootRefs.clear();
        rootRefs.push_back({topoNodes[rTopo].s196, bestU});
    } else {
        for (uint32_t u = 0; u < rawNodes.size(); u++) topoDfs(u);
    }

    size_t N = topoNodes.size();
    size_t chunkSz = (size_t)1 << chunkLog;
    size_t nLeaves = (N + chunkSz - 1) / chunkSz;
    int sDepth = ceilLog2(nLeaves);
    if (shardD > sDepth) shardD = sDepth;

    // Count eligible Stage-1 B-table states (sanitized: all are only==255!)
    vector<pair<uint32_t, State196>> bEntries;
    for (uint32_t i = 0; i < N; i++) {
        const State& st = topoNodes[i].s;
        if (st.h[3] == T - 1 && (st.f[3] == OPEN || st.f[3] == SEALED)) {
            bool ok = true;
            if (HAS_FREE) {
                for (int c = 0; c < 7; c++)
                    if (st.mix[c] > 1 || (st.h[c] > R + 1 && twoBlack(st, c))) ok = false;
            }
            if (ok) bEntries.push_back({i, topoNodes[i].s196});
        }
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
        uint32_t nEnt = (uint32_t)bEntries.size();
        fwrite(&nEnt, sizeof(uint32_t), 1, idxF);
        for (const auto& e : bEntries) {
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
                pbs.push(fn.planW.mode, 1);
                pbs.push(fn.planW.m, 3);
                if (fn.planW.mode == 1) {
                    pbs.push(fn.planW.y, 5);
                    pushCellWit(pbs, fn.planW.cw, true);
                }
            } else {
                nInternal++;
                for (const auto& fa : fn.actions) pushAction(pbs, fa);
            }
        }
        totalProofBits += pbs.bitLen;
        if (!dryRun) { sLeaves[L] = sbs.toHex(); pLeaves[L] = pbs.toHex(); }
    }

    if (dryRun) {
        printf("DRY-RUN78 OK %s : N=%zu (dbl=%zu plan=%zu node=%zu extPy=%zu), B-entries=%zu, T=%d R=%d free=%d, avg_proof=%.1f b/st\n",
               inPath, N, nDouble, nPlan, nInternal, nExtPy, bEntries.size(), T, R, HAS_FREE ? 1 : 0, (double)totalProofBits / N);
        return 0;
    }

    size_t nShards = (nLeaves + ((size_t)1 << shardD) - 1) >> shardD;
    auto emitTopTreeTo = [&](FILE* out, const char* prefix) {
        auto rec = [&](auto&& self, int depth, size_t pref) -> void {
            size_t firstLeaf = pref << depth;
            if (firstLeaf >= nLeaves) { fputs("PTree.empty", out); return; }
            if (depth == shardD) { fprintf(out, "%s_%zu", prefix, pref); return; }
            fputs("(PTree.node ", out);
            self(self, depth - 1, pref * 2);
            fputc(' ', out);
            self(self, depth - 1, pref * 2 + 1);
            fputc(')', out);
        };
        rec(rec, sDepth, 0);
    };

    string onlyRootHex, onlyRootProofHex;
    if (hasOnlyRoot) {
        FinalAction fa{onlyRootAct.r, onlyRootAct.seal, onlyRootAct.immCol, onlyRootAct.immWit, {}};
        for (const auto& ch : onlyRootAct.children) {
            uint32_t vRaw = rawMap.at(ch.canon);
            uint32_t vTopo = rawToTopo[vRaw];
            bool mir = !(topoNodes[vTopo].s196 == ch.s196);
            fa.children.push_back(FinalChild{mir, vTopo});
        }
        BitStream rbs; pushAction(rbs, fa);
        onlyRootHex = hex196(packState196(onlyRootState));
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

        // 1. Emit Data.lean (public sSub_k/pSub_k/dag/table196 + root constants)
        {
            FILE* out = fopen((subDir + "/Data.lean").c_str(), "w");
            if (!out) { perror("Data.lean"); return 2; }
            fprintf(out, "import C4W7.Check78Core\n\n");
            fprintf(out, "namespace C4W7.Certs.%s\n", modName.c_str());
            fprintf(out, "open C4W7.PackTree C4W7.Check78Core\n\n");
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
            fprintf(out, "\n\nnoncomputable def dag : C78Dag := {\n");
            fprintf(out, "  cfg := { T := %d, R := %d, hasFreeInBlock := %s }\n", T, R, HAS_FREE ? "true" : "false");
            fprintf(out, "  numNodes := %zu\n", N);
            fprintf(out, "  chunkLog := %d\n", chunkLog);
            fprintf(out, "  stateDepth := %d\n", sDepth);
            fprintf(out, "  stateTree := stateTree\n");
            fprintf(out, "}\n\n");
            fprintf(out, "noncomputable def table196 : StateTable196 := dag.toTable196\n\n");
            if (hasOnlyRoot) {
                fprintf(out, "def root196 : Nat := nat_lit %s\n", onlyRootHex.c_str());
                fprintf(out, "def rootWm : Nat := %d\n", onlyWm);
                fprintf(out, "def rootProof : Nat := nat_lit %s\n", onlyRootProofHex.c_str());
            } else {
                if (rootRefs.size() == 1) {
                    uint32_t vTopo = rawToTopo[rootRefs[0].second];
                    bool mir = !(topoNodes[vTopo].s196 == rootRefs[0].first);
                    fprintf(out, "def root196 : Nat := nat_lit %s\n", hex196(rootRefs[0].first).c_str());
                    fprintf(out, "def rootIdx : Nat := %u\n", vTopo);
                    fprintf(out, "def rootMir : Bool := %s\n", mir ? "true" : "false");
                }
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

        // 2. Emit parallel worker modules W00..W{nWorkers-1} (round-robin shard distribution)
        for (int w = 0; w < nWorkers; w++) {
            char wname[32]; sprintf(wname, "W%02d", w);
            FILE* out = fopen((subDir + "/" + wname + ".lean").c_str(), "w");
            if (!out) { perror("worker"); return 2; }
            fprintf(out, "import C4W7.Certs.%s.Data\n\n", modName.c_str());
            fprintf(out, "namespace C4W7.Certs.%s\n", modName.c_str());
            fprintf(out, "open C4W7.PackTree C4W7.Check78Core\n\n");
            for (size_t k = (size_t)w; k < nShards; k += (size_t)nWorkers) {
                fprintf(out, "theorem chk_%zu : checkSubtree78 dag %d %zu sSub_%zu pSub_%zu = true := by decide +kernel\n",
                        k, shardD, k, k, k);
            }
            fprintf(out, "\nend C4W7.Certs.%s\n", modName.c_str());
            fclose(out);
        }

        // 3. Emit Cert.lean combining all workers + exact root claims
        {
            FILE* out = fopen((subDir + "/Cert.lean").c_str(), "w");
            if (!out) { perror("Cert.lean"); return 2; }
            fprintf(out, "import C4W7.Certs.%s.Data\n", modName.c_str());
            for (int w = 0; w < nWorkers; w++)
                fprintf(out, "import C4W7.Certs.%s.W%02d\n", modName.c_str(), w);
            fprintf(out, "\n/-! Source: `%s` | kind: `C4E%c` | N=%zu | T=%d R=%d free=%s | B-entries=%zu -/\n",
                    inPath, (char)kind, N, T, R, HAS_FREE ? "true" : "false", bEntries.size());
            fprintf(out, "namespace C4W7.Certs.%s\n", modName.c_str());
            fprintf(out, "open C4W7.PackTree C4W7.Check78Core\n\n");
            fprintf(out, "theorem all_ok : checkSubtree78 dag %d 0 stateTree proofTree = true :=\n  ", sDepth);
            emitCombine(out, sDepth, 0, shardD, nLeaves);
            fprintf(out, "\n\ntheorem cert_ok : check78All dag proofTree = true := by\n");
            fprintf(out, "  unfold check78All\n");
            fprintf(out, "  have h1 : dag.cfg.valid = true := by decide\n");
            fprintf(out, "  have h2 : Nat.ble 1 dag.numNodes = true := by decide\n");
            fprintf(out, "  have h3 : checkSubtree78 dag dag.stateDepth 0 dag.stateTree proofTree = true := all_ok\n");
            fprintf(out, "  rw [h1, h2, h3]; rfl\n\n");
            if (hasOnlyRoot) {
                fprintf(out, "theorem only_root_ok : checkOnlyRoot78 dag root196 rootWm rootProof = true := by\n");
                fprintf(out, "  decide +kernel\n\n");
            } else {
                if (rootRefs.size() == 1) {
                    fprintf(out, "theorem root_state : PTree.get196 dag.chunkLog dag.stateDepth dag.stateTree rootIdx = (if rootMir then mirrorState196 root196 else root196) := by\n");
                    fprintf(out, "  decide +kernel\n\n");
                }
                fprintf(out, "theorem root_list_ok : checkRoots78 dag rootList = true := by\n");
                fprintf(out, "  decide +kernel\n\n");
            }
            fprintf(out, "end C4W7.Certs.%s\n", modName.c_str());
            fclose(out);
        }

        printf("EXPORTED78_MULTI %s : N=%zu (dbl=%zu plan=%zu node=%zu extPy=%zu planUpRej=%zu), B-entries=%zu, depth=%d shardD=%d shards=%zu workers=%d, avg_proof=%.1f b/st -> %s\n",
               modName.c_str(), N, nDouble, nPlan, nInternal, nExtPy, gPlanUpReject, bEntries.size(),
               sDepth, shardD, nShards, nWorkers, (double)totalProofBits / N, subDir.c_str());
        return 0;
    }

    filesystem::create_directories(outDir);
    string leanPath = outDir + "/" + modName + ".lean";
    FILE* out = fopen(leanPath.c_str(), "w");
    if (!out) { perror("out"); return 2; }

    fprintf(out, "import C4W7.Check78Core\n\n");
    fprintf(out, "namespace C4W7.Certs.%s\n", modName.c_str());
    fprintf(out, "open C4W7.PackTree C4W7.Check78Core\n\n");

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

    fprintf(out, "\n\nnoncomputable def dag : C78Dag := {\n");
    fprintf(out, "  cfg := { T := %d, R := %d, hasFreeInBlock := %s }\n", T, R, HAS_FREE ? "true" : "false");
    fprintf(out, "  numNodes := %zu\n", N);
    fprintf(out, "  chunkLog := %d\n", chunkLog);
    fprintf(out, "  stateDepth := %d\n", sDepth);
    fprintf(out, "  stateTree := stateTree\n");
    fprintf(out, "}\n\n");
    fprintf(out, "noncomputable def table196 : StateTable196 := dag.toTable196\n\n");

    for (size_t k = 0; k < nShards; k++) {
        fprintf(out, "private theorem chk_%zu : checkSubtree78 dag %d %zu sSub_%zu pSub_%zu = true := by decide +kernel\n",
                k, shardD, k, k, k);
    }
    fprintf(out, "\ntheorem all_ok : checkSubtree78 dag %d 0 stateTree proofTree = true :=\n  ", sDepth);
    emitCombine(out, sDepth, 0, shardD, nLeaves);
    fprintf(out, "\n\ntheorem cert_ok : check78All dag proofTree = true := by\n");
    fprintf(out, "  unfold check78All\n");
    fprintf(out, "  have h1 : dag.cfg.valid = true := by decide\n");
    fprintf(out, "  have h2 : Nat.ble 1 dag.numNodes = true := by decide\n");
    fprintf(out, "  have h3 : checkSubtree78 dag dag.stateDepth 0 dag.stateTree proofTree = true := all_ok\n");
    fprintf(out, "  rw [h1, h2, h3]; rfl\n\n");

    if (hasOnlyRoot) {
        fprintf(out, "theorem root_ok : checkOnlyRoot78 dag (nat_lit %s) %d (nat_lit %s) = true := by decide +kernel\n\n",
                onlyRootHex.c_str(), onlyWm, onlyRootProofHex.c_str());
    } else {
        fprintf(out, "theorem roots_ok : checkRoots78 dag [\n");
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

    printf("EXPORTED78 %s : N=%zu (dbl=%zu plan=%zu node=%zu extPy=%zu), B-entries=%zu, depth=%d shardD=%d shards=%zu, avg_proof=%.1f b/st -> %s\n",
           inPath, N, nDouble, nPlan, nInternal, nExtPy, bEntries.size(),
           sDepth, shardD, nShards, (double)totalProofBits / N, leanPath.c_str());
    return 0;
}
