// Multi-File Sharded PackTree Exporter for C4W7.Check5Core v3
// Splits chk_k theorems across K parallel worker Lean modules (W00..W{K-1}) importing Data.lean,
// enabling full 16-core parallel `lean` compilation AND `leanchecker -v` replay!
// Also emits `root_state : PTree.get175 ... (dag.numNodes - 1) = nat_lit 0x...` in Cert.lean.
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
static const int ROWS = 17;
static int cap_[7], HX = 0, N0 = 0, SOFT = 0, LOW = 0, FILL = 0, BOARD = ROWS;
static int CAP = 0;
static bool FIXEDH = false;

static inline Set cell(int c, int r) { return (Set)1 << (c * 17 + r); }
struct Line { Set s; bool vert; };
static vector<Line> LINES;
static vector<uint8_t> D;
static size_t pos = 0;
static void fail(const char* m) { fprintf(stderr, "EXPORT REJECTED at byte %zu: %s\n", pos, m); exit(1); }
static uint8_t rd() { if (pos >= D.size()) fail("stream ends early"); return D[pos++]; }

enum { OPEN = 0, CLOSED = 1, FLIPPED = 2, SEALED = 3 };
struct State { Set B, W; int h[7], f[7]; };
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
    for (int i = 0; i < 7; i++) {
        uint64_t v = (uint64_t)((s.B >> (17 * i)) & 0x1FFFF);
        if (i < 3) k.a = k.a << 17 | v;
        else if (i < 6) k.b = k.b << 17 | v;
        else k.c = v;
    }
    for (int i = 0; i < 7; i++) k.d = k.d << 7 | (uint64_t)(s.h[i] * 4 + s.f[i]);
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
static bool less_(const Key& x, const Key& y) {
    return x.a != y.a ? x.a < y.a : x.b != y.b ? x.b < y.b : x.c != y.c ? x.c < y.c : x.d < y.d;
}
static Key canonKey(const State& s) { return min(keyOf(s), keyOf(mirrored(s)), less_); }

static bool realFour(Set x) { for (auto& l : LINES) if ((x & l.s) == l.s) return true; return false; }
static bool can(Set P, Set V, Set C) {
    for (auto& l : LINES) { Set t = l.vert ? V : P; if ((t & l.s) == l.s && (l.vert || (C & l.s) != l.s)) return true; }
    return false;
}
static bool flat(Set P, Set C) {
    for (auto& l : LINES) if (!l.vert && (P & l.s) == l.s && (C & l.s) != l.s) return true;
    return false;
}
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
static int poison(const State& s, Set bc, int c) {
    if (!live(s, c)) return 99;
    for (int y = s.h[c] + 1; y < BOARD; y += 2) if (bc & cell(c, y)) return y;
    return 99;
}
static Set own(const State& s, Set bc, int c) {
    if (s.f[c] == FLIPPED) return HX ? above(s, c, 1) & ~cell(c, HX - 1) : above(s, c, 1);
    if (FILL && s.f[c] == CLOSED) { Set q = 0; for (int r = FILL + 1; r < BOARD; r += 2) q |= cell(c, r); return q; }
    Set p = 0; int lim = poison(s, bc, c);
    for (int r = s.h[c]; r < BOARD && r < lim; r += 2) p |= cell(c, r);
    if (HX && live(s, c) && oddCol(s, c)) p &= ~cell(c, HX - 1);
    return p;
}
static Set nextCells(const State& s, int c) { return s.h[c] < BOARD ? cell(c, s.h[c]) : 0; }
static Set coveredCells(const State& s) {
    Set k = 0;
    for (int c = 0; c < 7; c++) for (int r = 0; r < BOARD; r++) {
        bool y = (r <= s.h[c]) ? (r > 0 && (s.B & cell(c, r - 1))) : true;
        if (y) k |= cell(c, r);
    }
    return k;
}
static bool tempo(unsigned both, unsigned bo, Set P0, Set V0, const Set* U, Set C, const State& s) {
    for (int w = 0; w < 7; w++) if (both >> w & 1) {
        unsigned rest = both & ~(1u << w); bool ok = false; Set P = P0, V = V0;
        if (HX && oddCol(s, w)) { P |= cell(w, HX - 1); if (s.h[w] == HX - 1) V |= cell(w, HX - 1); }
        if (can(P, V, C)) return false;
        for (int f = 0; f < 7 && !ok; f++) if ((rest | bo) >> f & 1) {
            Set Q = P | U[f];
            if (!flat(Q, C) && tempo(rest & ~(1u << f), bo & ~(1u << f), Q, V, U, C, s)) ok = true;
        }
        if (!ok) return false;
    }
    return true;
}
static bool findPlanWitness(const State& s, Set bc, uint8_t& outPlanBits) {
    Set ow[7], U[7]; unsigned odd = 0, frz = 0;
    for (int c = 0; c < 7; c++) {
        ow[c] = own(s, bc, c); U[c] = above(s, c, 1); if (HX) U[c] &= ~cell(c, HX - 1);
        if (live(s, c) && oddCol(s, c)) { odd |= 1u << c; if (poison(s, bc, c) < 99) frz |= 1u << c; }
    }
    Set P = s.W, V = s.W, C = coveredCells(s);
    for (int c = 0; c < 7; c++) { P |= ow[c]; V |= ow[c] & nextCells(s, c); }
    if (frz && !can(P, V, C)) {
        for (int m = 0; m < 7; m++) if (frz >> m & 1) {
            if (tempo(odd & ~frz, frz & ~(1u << m), P, V, U, C, s)) {
                outPlanBits = (uint8_t)((0u) | ((uint32_t)m << 1));
                return true;
            }
        }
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
        if (tempo((odd & ~frz) | (1u << m), frz, Q, VV, U2, C2, s)) {
            outPlanBits = (uint8_t)(1u | ((uint32_t)m << 1) | ((uint32_t)y << 4));
            return true;
        }
    }
    return false;
}

static void drop(State& s, int c, int who) { (who ? s.W : s.B) |= cell(c, s.h[c]); s.h[c]++; }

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
    void pushRaw175(uint64_t lo, uint64_t mid, uint64_t hi) {
        push(lo, 64); push(mid, 64); push(hi, 47);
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

struct State175 {
    uint64_t lo, mid, hi;
    bool operator==(const State175& o) const { return lo == o.lo && mid == o.mid && hi == o.hi; }
    string toHex() const {
        BitStream bs; bs.pushRaw175(lo, mid, hi); return bs.toHex();
    }
};
static State175 packState175(const State& s) {
    BitStream bs;
    for (int c = 0; c < 7; c++) bs.push((uint64_t)((s.B >> (17 * c)) & 0x1FFFF), 19);
    for (int c = 0; c < 7; c++) bs.push((uint64_t)(s.h[c] | (s.f[c] << 4)), 6);
    while (bs.w.size() < 3) bs.w.push_back(0);
    return State175{bs.w[0], bs.w[1], bs.w[2]};
}

struct RawAction {
    int c; uint8_t r; uint8_t seal; Key childCanon; State175 child175;
};
struct RawNode {
    State s; State175 s175; uint8_t tag; bool sym; uint8_t py[7]; uint8_t leafBits;
    vector<RawAction> actions;
};
static unordered_map<Key, uint32_t, KH> rawMap;
static vector<RawNode> rawNodes;

static uint32_t parseVisit(const State& s) {
    Key ck = canonKey(s);
    auto it = rawMap.find(ck);
    if (it != rawMap.end()) return it->second;
    uint32_t myRaw = (uint32_t)rawNodes.size();
    rawMap[ck] = myRaw;
    rawNodes.push_back(RawNode{});
    rawNodes[myRaw].s = s;
    rawNodes[myRaw].s175 = packState175(s);
    memset(rawNodes[myRaw].py, 0, sizeof rawNodes[myRaw].py);

    for (int c = 0; c < 7; c++) {
        bool filled = FILL && s.f[c] == CLOSED;
        if (filled) { if (s.h[c] != FILL) fail("bad filled height"); continue; }
        if (s.h[c] > CAP + (HX ? 0 : 1)) fail("col too high");
        if ((s.f[c] == CLOSED || s.f[c] == FLIPPED) && s.h[c] % 2 == 0) fail("tempo flag on even col");
    }
    Set bc = blackCells(s), WP = s.W, WV = s.W, CV = coveredCells(s);
    for (int c = 0; c < 7; c++) if (sealedCol(s, c)) { Set o = own(s, bc, c); WP |= o; WV |= o & nextCells(s, c); }
    if (realFour(s.B)) fail("black already has four");
    if (can(WP, WV, CV)) fail("white wins in sealed");
    int thrCols[7], thr = 0;
    for (int c = 0; c < 7; c++) if (!sealedCol(s, c)) {
        Set x = cell(c, s.h[c]);
        if (can(WP | x, WV | x, CV)) fail("white wins at once");
        if (bc & x) thrCols[thr++] = c;
    }
    if (HX) for (int c = 0; c < 7; c++) if (sealedCol(s, c) && live(s, c) && oddCol(s, c) && s.h[c] < HX && poison(s, bc, c) == 99 &&
        can(WP | cell(c, HX - 1), WV | (s.h[c] == HX - 1 ? cell(c, HX - 1) : 0), CV)) fail("white wins top of odd col");

    uint8_t tag = rd();
    auto recordPoisons = [&](bool includeOpen) {
        for (int c = 0; c < 7; c++) {
            if (includeOpen || sealedCol(s, c)) {
                int p = poison(s, bc, c);
                if (p < 99) {
                    if (p <= 0 || p >= 16) fail("poison out of 4-bit range");
                    rawNodes[myRaw].py[c] = (uint8_t)p;
                }
            }
        }
    };

    if (tag == 'L') {
        if (thr >= 2) {
            rawNodes[myRaw].tag = 0; rawNodes[myRaw].sym = false;
            recordPoisons(false);
            rawNodes[myRaw].leafBits = (uint8_t)(thrCols[0] | (thrCols[1] << 3));
            return myRaw;
        }
        uint8_t pb = 0;
        if (!findPlanWitness(s, bc, pb)) fail("leaf not justified");
        rawNodes[myRaw].tag = 1; rawNodes[myRaw].sym = false;
        recordPoisons(true);
        rawNodes[myRaw].leafBits = pb;
        return myRaw;
    }
    if (tag != 'N') fail("bad tag");
    rawNodes[myRaw].tag = 2;
    State ms = mirrored(s);
    bool sym = (keyOf(s) == keyOf(ms));
    rawNodes[myRaw].sym = sym;
    recordPoisons(false);

    int acts = 0;
    vector<State> nextStates;
    vector<RawAction> actsVec;
    for (int a = 0; a < 14; a++) {
        int c = a % 7; State t = s; int fresh = -1; bool legal;
        if (a < 7) legal = !sealedCol(s, c);
        else legal = sealedCol(s, c) && live(s, c) && s.h[c] % 2 == 1 && poison(s, bc, c) == 99 && !(HX && s.h[c] >= HX);
        if (!legal) continue;
        acts++;
        if (sym && c > 3) continue;
        if (a < 7) { drop(t, c, 1); if (!HX && t.h[c] == CAP) fresh = c; }
        else { t.f[c] = CLOSED; if (FILL) for (int r = s.h[c]; r < FILL; r++) drop(t, c, (r - s.h[c]) % 2 ? 0 : 1); }
        bool open[7]; Set b2 = blackCells(t); int immCol = -1;
        for (int d = 0; d < 7; d++) {
            open[d] = t.f[d] == OPEN && (t.h[d] < CAP || d == fresh);
            if (open[d] && (b2 & cell(d, t.h[d]))) { if (immCol < 0) immCol = d; }
        }
        if (immCol >= 0) {
            actsVec.push_back(RawAction{c, 15, (uint8_t)immCol, Key{}, State175{}});
            continue;
        }
        int r = rd(), m = rd();
        if (r < 7) { if (!open[r]) fail("reply not open"); drop(t, r, 0); }
        else if (r < 14) {
            int d = r - 7;
            if (open[d] || !live(t, d) || t.h[d] % 2 == 0 || !sealedCol(t, d) || (HX && t.h[d] >= HX)) fail("illegal tempo");
            t.f[d] = FLIPPED;
        } else fail("bad reply");
        for (int d = 0; d < 7; d++) if (m >> d & 1) { if (t.f[d] != OPEN) fail("seal twice"); t.f[d] = SEALED; }
        actsVec.push_back(RawAction{c, (uint8_t)r, (uint8_t)m, canonKey(t), packState175(t)});
        nextStates.push_back(t);
    }
    if (!acts) fail("no legal acts");
    sort(actsVec.begin(), actsVec.end(), [](const RawAction& x, const RawAction& y) { return x.c < y.c; });
    rawNodes[myRaw].actions = std::move(actsVec);
    for (const State& nt : nextStates) parseVisit(nt);
    return myRaw;
}

struct FinalAction { uint8_t r; uint8_t seal; bool mir; uint32_t childIdx; };
struct FinalNode {
    State175 s175; uint8_t tag; bool sym; uint8_t py[7]; uint8_t leafBits;
    vector<FinalAction> actions;
};
static vector<int> rawMark;
static vector<uint32_t> rawToTopo;
static vector<FinalNode> topoNodes;

// Iterative post-order DFS to prevent stack overflow on deep graphs (up to 6M+ nodes)
static uint32_t topoSort(uint32_t rootRaw) {
    struct Frame { uint32_t u; size_t edgeIdx; };
    vector<Frame> st;
    st.push_back({rootRaw, 0});
    rawMark[rootRaw] = 1;
    while (!st.empty()) {
        auto& fr = st.back();
        const RawNode& rn = rawNodes[fr.u];
        if (rn.tag == 2 && fr.edgeIdx < rn.actions.size()) {
            const auto& act = rn.actions[fr.edgeIdx++];
            if (act.r == 15) continue;
            uint32_t vRaw = rawMap.at(act.childCanon);
            if (rawMark[vRaw] == 0) {
                rawMark[vRaw] = 1;
                st.push_back({vRaw, 0});
            } else if (rawMark[vRaw] == 1) {
                fprintf(stderr, "CYCLE DETECTED!\n"); exit(1);
            }
            continue;
        }
        uint32_t u = fr.u;
        st.pop_back();
        FinalNode fn;
        fn.s175 = rn.s175; fn.tag = rn.tag; fn.sym = rn.sym;
        memcpy(fn.py, rn.py, 7); fn.leafBits = rn.leafBits;
        if (rn.tag == 2) {
            for (const auto& act : rn.actions) {
                FinalAction fa{act.r, act.seal, false, 0};
                if (act.r != 15) {
                    uint32_t vRaw = rawMap.at(act.childCanon);
                    uint32_t vTopo = rawToTopo[vRaw];
                    fa.childIdx = vTopo;
                    if (topoNodes[vTopo].s175 == act.child175) fa.mir = false;
                    else {
                        if (!(packState175(mirrored(rawNodes[vRaw].s)) == act.child175)) {
                            fprintf(stderr, "INTERNAL ERROR: child175 mismatch!\n"); exit(1);
                        }
                        fa.mir = true;
                    }
                }
                fn.actions.push_back(fa);
            }
        }
        uint32_t myTopo = (uint32_t)topoNodes.size();
        for (const auto& fa : fn.actions) if (fa.r < 14 && fa.childIdx >= myTopo) {
            fprintf(stderr, "INTERNAL ERROR: topo order violated!\n"); exit(1);
        }
        topoNodes.push_back(std::move(fn));
        rawToTopo[u] = myTopo;
        rawMark[u] = 2;
    }
    return rawToTopo[rootRaw];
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
    if (firstLeaf >= nLeaves) { fputs("checkSubtree_empty", out); return; }
    if (depth == shardD) { fprintf(out, "chk_%zu", pref); return; }
    fputs("(checkSubtree_node ", out);
    emitCombine(out, depth - 1, pref * 2, shardD, nLeaves);
    fputc(' ', out);
    emitCombine(out, depth - 1, pref * 2 + 1, shardD, nLeaves);
    fputc(')', out);
}

int main(int ac, char** av) {
    if (ac < 4) {
        fprintf(stderr, "usage: c4e5_multi_export <in.c4e> <certs_root_dir> <ModName> [chunkLog=4] [shardSubDepth=4] [maxWorkers=16]\n");
        return 2;
    }
    const char* inPath = av[1];
    string certsRoot = av[2];
    string modName = av[3];
    int chunkLog = ac > 4 ? atoi(av[4]) : 4;
    int shardD = ac > 5 ? atoi(av[5]) : 4; // 2^(chunkLog + shardD) states per chk_k
    int maxWorkers = ac > 6 ? atoi(av[6]) : 16;

    FILE* f = fopen(inPath, "rb");
    if (!f) { perror("open"); return 2; }
    fseek(f, 0, SEEK_END); D.resize(ftell(f)); rewind(f);
    if (fread(D.data(), 1, D.size(), f) != D.size()) return 2;
    fclose(f);

    if (rd() != 'C' || rd() != '4' || rd() != 'E') fail("header");
    int ver = rd(); if (ver != '2' && ver != '3') fail("ver");
    for (int c = 0; c < 7; c++) cap_[c] = rd();
    CAP = cap_[0];
    for (int c = 1; c < 7; c++) if (cap_[c] != CAP) fail("non-uniform cap");
    HX = rd(); N0 = rd(); SOFT = rd(); if (ver == '3') FILL = rd();
    if (N0 != 0 || SOFT != 0) fail("only N0=0 SOFT=0 supported");
    if (HX) { if (HX != CAP || FILL != CAP) fail("expected HX=FILL=CAP"); FIXEDH = true; BOARD = CAP; LOW = CAP; }
    else { if (FILL != 0) fail("expected FILL=0 for HX=0"); FIXEDH = false; BOARD = 17; LOW = CAP + 2; }

    for (int c = 0; c < 7; c++) for (int r = 0; r < BOARD; r++) for (int k = 0; k < 4; k++) {
        int dc = k ? 1 : 0, dr = k == 0 ? 1 : k == 1 ? 0 : k == 2 ? 1 : -1;
        int ec = c + 3 * dc, er = r + 3 * dr;
        if (ec > 6 || er < 0 || er >= BOARD) continue;
        Line l; l.s = 0; l.vert = (k == 0);
        for (int i = 0; i < 4; i++) l.s |= cell(c + i * dc, r + i * dr);
        LINES.push_back(l);
    }

    State s; memset(&s, 0, sizeof s);
    int n = rd(); string histStr;
    for (int i = 0; i < n; i++) {
        int c = rd(); if (c > 6) fail("history");
        histStr += char('0' + c);
        drop(s, c, i % 2);
        if (realFour(s.B) || realFour(s.W)) fail("game over in history");
    }
    int tr0 = rd(), wm = (ver == '3') ? rd() : 255, bFirst = rd();
    if (tr0 != 0 || wm != 255) fail("expected tr0=0 wm=255");
    if (bFirst == 255) { if (n % 2 == 0) fail("White must be to move"); }
    else { if (n % 2) fail("Black must be to move"); drop(s, bFirst, 0); }

    rawMap.reserve(1 << 20);
    uint32_t rootRaw = parseVisit(s);
    if (pos != D.size()) fail("extra bytes");

    rawMark.assign(rawNodes.size(), 0);
    rawToTopo.assign(rawNodes.size(), 0);
    uint32_t rootTopo = topoSort(rootRaw);
    if (rootTopo != topoNodes.size() - 1) { fprintf(stderr, "root not last!\n"); return 1; }

    size_t N = topoNodes.size();
    size_t chunkSz = (size_t)1 << chunkLog;
    size_t nLeaves = (N + chunkSz - 1) / chunkSz;
    int sDepth = ceilLog2(nLeaves);
    if (shardD > sDepth) shardD = sDepth;

    vector<string> sLeaves(nLeaves), pLeaves(nLeaves);
    for (size_t L = 0; L < nLeaves; L++) {
        BitStream sbs, pbs;
        for (size_t j = 0; j < chunkSz && L * chunkSz + j < N; j++) {
            const auto& fn = topoNodes[L * chunkSz + j];
            sbs.pushRaw175(fn.s175.lo, fn.s175.mid, fn.s175.hi);
            bool hasPy = false;
            for (int c = 0; c < 7; c++) if (fn.py[c] != 0) hasPy = true;
            pbs.push(fn.tag, 2);
            pbs.push(fn.sym ? 1 : 0, 1);
            pbs.push(hasPy ? 1 : 0, 1);
            if (hasPy) for (int c = 0; c < 7; c++) pbs.push(fn.py[c], 4);
            if (fn.tag == 0) pbs.push(fn.leafBits, 6);
            else if (fn.tag == 1) pbs.push(fn.leafBits, 8);
            else {
                for (const auto& fa : fn.actions) {
                    pbs.push(fa.r, 4);
                    if (fa.r == 15) pbs.push(fa.seal, 3);
                    else {
                        pbs.push(fa.seal, 7);
                        pbs.push(fa.mir ? 1 : 0, 1);
                        pbs.push(fa.childIdx, 26);
                    }
                }
            }
        }
        sLeaves[L] = sbs.toHex();
        pLeaves[L] = pbs.toHex();
    }

    size_t nShards = (nLeaves + ((size_t)1 << shardD) - 1) >> shardD;
    int nWorkers = (int)min((size_t)maxWorkers, nShards);
    if (nWorkers < 1) nWorkers = 1;

    string subDir = certsRoot + "/" + modName;
    filesystem::create_directories(subDir);

    // 1. Emit Data.lean
    {
        FILE* out = fopen((subDir + "/Data.lean").c_str(), "w");
        if (!out) { perror("Data.lean"); return 2; }
        fprintf(out, "import C4W7.Check5Core\n\n");
        fprintf(out, "namespace C4W7.Certs.%s\n", modName.c_str());
        fprintf(out, "open C4W7.PackTree C4W7.Check5Core\n\n");
        for (size_t k = 0; k < nShards; k++) {
            fprintf(out, "noncomputable def sSub_%zu : PTree :=\n  ", k);
            emitPTree(out, sLeaves, shardD, k << shardD);
            fprintf(out, "\nnoncomputable def pSub_%zu : PTree :=\n  ", k);
            emitPTree(out, pLeaves, shardD, k << shardD);
            fprintf(out, "\n");
        }
        auto emitTopTree = [&](const char* prefix) {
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
        fprintf(out, "\nnoncomputable def stateTree : PTree :=\n  ");
        emitTopTree("sSub");
        fprintf(out, "\n\nnoncomputable def proofTree : PTree :=\n  ");
        emitTopTree("pSub");
        fprintf(out, "\n\nnoncomputable def dag : C5Dag := {\n");
        fprintf(out, "  cfg := { cap := %d, fixedH := %s }\n", CAP, FIXEDH ? "true" : "false");
        fprintf(out, "  numNodes := %zu\n", N);
        fprintf(out, "  chunkLog := %d\n", chunkLog);
        fprintf(out, "  stateDepth := %d\n", sDepth);
        fprintf(out, "  stateTree := stateTree\n");
        fprintf(out, "}\n\n");
        fprintf(out, "def root175 : Nat := nat_lit %s\n", topoNodes.back().s175.toHex().c_str());
        fprintf(out, "end C4W7.Certs.%s\n", modName.c_str());
        fclose(out);
    }

    // 2. Emit worker modules W00..W{nWorkers-1} (round-robin shard distribution for balanced load!)
    for (int w = 0; w < nWorkers; w++) {
        char wname[32]; sprintf(wname, "W%02d", w);
        FILE* out = fopen((subDir + "/" + wname + ".lean").c_str(), "w");
        if (!out) { perror("worker"); return 2; }
        fprintf(out, "import C4W7.Certs.%s.Data\n\n", modName.c_str());
        fprintf(out, "namespace C4W7.Certs.%s\n", modName.c_str());
        fprintf(out, "open C4W7.PackTree C4W7.Check5Core\n\n");
        for (size_t k = (size_t)w; k < nShards; k += (size_t)nWorkers) {
            fprintf(out, "theorem chk_%zu : checkSubtree dag %d %zu sSub_%zu pSub_%zu = true := by decide +kernel\n",
                    k, shardD, k, k, k);
        }
        fprintf(out, "\nend C4W7.Certs.%s\n", modName.c_str());
        fclose(out);
    }

    // 3. Emit Cert.lean combining all workers + root_state
    {
        FILE* out = fopen((subDir + "/Cert.lean").c_str(), "w");
        if (!out) { perror("Cert.lean"); return 2; }
        fprintf(out, "import C4W7.Certs.%s.Data\n", modName.c_str());
        for (int w = 0; w < nWorkers; w++) {
            fprintf(out, "import C4W7.Certs.%s.W%02d\n", modName.c_str(), w);
        }
        fprintf(out, "\n/-! Source: `%s` | history: `%s` | bFirst: `%d` | N=%zu | cap=%d | fixedH=%s -/\n",
                inPath, histStr.c_str(), bFirst, N, CAP, FIXEDH ? "true" : "false");
        fprintf(out, "namespace C4W7.Certs.%s\n", modName.c_str());
        fprintf(out, "open C4W7.PackTree C4W7.Check5Core\n\n");
        fprintf(out, "theorem all_ok : checkSubtree dag %d 0 stateTree proofTree = true :=\n  ", sDepth);
        emitCombine(out, sDepth, 0, shardD, nLeaves);
        fprintf(out, "\n\ntheorem cert_ok : check5All dag proofTree = true := by\n");
        fprintf(out, "  unfold check5All\n");
        fprintf(out, "  have h1 : dag.cfg.valid = true := by decide\n");
        fprintf(out, "  have h2 : Nat.ble 1 dag.numNodes = true := by decide\n");
        fprintf(out, "  have h3 : checkSubtree dag dag.stateDepth 0 dag.stateTree proofTree = true := all_ok\n");
        fprintf(out, "  rw [h1, h2, h3]; rfl\n\n");
        fprintf(out, "theorem root_state : PTree.get175 dag.chunkLog dag.stateDepth dag.stateTree %zu = root175 := by\n", N - 1);
        fprintf(out, "  decide +kernel\n\n");
        fprintf(out, "end C4W7.Certs.%s\n", modName.c_str());
        fclose(out);
    }

    printf("EXPORTED_MULTI %s : N=%zu hist=%s bFirst=%d cap=%d fixedH=%s depth=%d shardD=%d shards=%zu workers=%d -> %s\n",
           modName.c_str(), N, histStr.c_str(), bFirst, CAP, FIXEDH ? "true" : "false",
           sDepth, shardD, nShards, nWorkers, subDir.c_str());
    return 0;
}
