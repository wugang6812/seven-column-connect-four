// Pure-math df-pn (Depth-First Proof-Number Search) solver for C4E2 / C4E3 (check5) certificates.
// Pure combinatorial search, zero external dependencies. Uses O(1) 128-bit bitboard ops (stride 18,
// bit 17 sentinel guard per column) for exact check5 semantics, compatible with both
// checkers/check5.cpp and tools/c4e5_export.cpp (N0=0, SOFT=0, uniform CAP).
#include <cstdio>
#include <cstdlib>
#include <cstring>
#include <cstdint>
#include <vector>
#include <string>
#include <algorithm>
#include <unordered_map>
#include <unordered_set>
#include <chrono>
using namespace std;

typedef unsigned __int128 Set;
static const int ROWS = 17;
static const int STRIDE = 18; // bit 17 of every column is always 0 (sentinel guard -> zero wraparound)
static int CAP = 6, HX = 0, FILL = 0, LOW = 8, BOARD = ROWS;
static Set V_BOARD = 0, V_LOW = 0;

static inline Set cell(int c, int r) { return (Set)1 << (c * STRIDE + r); }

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

static inline Key keyOf(const State& s) {
    Key k{0, 0, 0, 0};
    for (int i = 0; i < 7; i++) {
        uint64_t v = (uint64_t)((s.B >> (STRIDE * i)) & 0x1FFFF);
        if (i < 3) k.a = k.a << 17 | v;
        else if (i < 6) k.b = k.b << 17 | v;
        else k.c = v;
    }
    for (int i = 0; i < 7; i++) k.d = k.d << 7 | (uint64_t)(s.h[i] * 4 + s.f[i]);
    return k;
}

static inline State mirrored(const State& s) {
    State t = s; t.B = t.W = 0;
    for (int c = 0; c < 7; c++) {
        t.B |= ((s.B >> (STRIDE * c)) & 0x1FFFF) << (STRIDE * (6 - c));
        t.W |= ((s.W >> (STRIDE * c)) & 0x1FFFF) << (STRIDE * (6 - c));
        t.h[6 - c] = s.h[c]; t.f[6 - c] = s.f[c];
    }
    return t;
}

static inline bool less_(const Key& x, const Key& y) {
    return x.a != y.a ? x.a < y.a : x.b != y.b ? x.b < y.b : x.c != y.c ? x.c < y.c : x.d < y.d;
}

// O(1) bitboard 4-in-a-row checks (100% equivalent to explicit LINES loop because bit 17 is always 0)
static inline bool hasVert4(Set x) {
    Set m = x & (x >> 1);
    return (m & (m >> 2)) != 0;
}
static inline bool realFour(Set x) {
    Set m;
    m = x & (x >> 1);  if (m & (m >> 2))  return true;
    m = x & (x >> 18); if (m & (m >> 36)) return true;
    m = x & (x >> 19); if (m & (m >> 38)) return true;
    m = x & (x >> 17); if (m & (m >> 34)) return true;
    return false;
}
static inline bool flat(Set P, Set C) {
    Set p2, p4, c2, c4;
    p2 = P & (P >> 18); p4 = p2 & (p2 >> 36); if (p4) { c2 = C & (C >> 18); c4 = c2 & (c2 >> 36); if (p4 & ~c4) return true; }
    p2 = P & (P >> 19); p4 = p2 & (p2 >> 38); if (p4) { c2 = C & (C >> 19); c4 = c2 & (c2 >> 38); if (p4 & ~c4) return true; }
    p2 = P & (P >> 17); p4 = p2 & (p2 >> 34); if (p4) { c2 = C & (C >> 17); c4 = c2 & (c2 >> 34); if (p4 & ~c4) return true; }
    return false;
}
static inline bool can(Set P, Set V, Set C) {
    return hasVert4(V) || flat(P, C);
}

static inline Set threatsDir(Set b, Set e, int d) {
    Set b1 = b >> d, b2 = b >> (2 * d), b3 = b >> (3 * d);
    Set bl1 = b << d, bl2 = b << (2 * d), bl3 = b << (3 * d);
    Set r = (e & b1 & b2 & b3)
          | (bl1 & e & b1 & b2)
          | (bl2 & bl1 & e & b1)
          | (bl3 & bl2 & bl1 & e);
    return r;
}

static inline Set blackCells(const State& s) {
    Set b = s.B;
    Set e = V_BOARD & ~(b | s.W);
    Set z = threatsDir(b, e, 1)
          | threatsDir(b, e, 18)
          | threatsDir(b, e, 19)
          | threatsDir(b, e, 17);
    return z & V_LOW;
}

// Precomputed column masks for O(1) above/covered/own
static Set ABOVE_STEP1[7][18];
static Set ABOVE_STEP2[7][18];
static Set ABOVE_STRICT[7][18]; // r > h[c]
static Set FILL_CLOSED_MASK[7];

static void initMasks() {
    V_BOARD = 0; V_LOW = 0;
    for (int c = 0; c < 7; c++) {
        for (int r = 0; r < BOARD; r++) V_BOARD |= cell(c, r);
        for (int r = 0; r < LOW && r < BOARD; r++) V_LOW |= cell(c, r);
        FILL_CLOSED_MASK[c] = 0;
        if (FILL) for (int r = FILL + 1; r < BOARD; r += 2) FILL_CLOSED_MASK[c] |= cell(c, r);
        for (int h = 0; h <= BOARD; h++) {
            Set s1 = 0, s2 = 0, st = 0;
            for (int r = h; r < BOARD; r++) s1 |= cell(c, r);
            for (int r = h; r < BOARD; r += 2) s2 |= cell(c, r);
            for (int r = h + 1; r < BOARD; r++) st |= cell(c, r);
            ABOVE_STEP1[c][h] = s1;
            ABOVE_STEP2[c][h] = s2;
            ABOVE_STRICT[c][h] = st;
        }
    }
}

static inline bool live(const State& s, int c) { return s.f[c] == OPEN || s.f[c] == SEALED; }
static inline bool oddCol(const State& s, int c) { return (s.h[c] & 1) != 0; }
static inline bool sealedCol(const State& s, int c) { return s.f[c] != OPEN || s.h[c] >= CAP; }

static inline int poison(const State& s, Set bc, int c) {
    if (!live(s, c)) return 99;
    uint32_t colBc = (uint32_t)((bc >> (STRIDE * c)) & 0x1FFFF);
    if (!colBc) return 99;
    for (int y = s.h[c] + 1; y < BOARD; y += 2) if (colBc >> y & 1) return y;
    return 99;
}
static inline Set own(const State& s, Set bc, int c, int pVal) {
    if (s.f[c] == FLIPPED) return HX ? (ABOVE_STEP1[c][s.h[c]] & ~cell(c, HX - 1)) : ABOVE_STEP1[c][s.h[c]];
    if (FILL && s.f[c] == CLOSED) return FILL_CLOSED_MASK[c];
    Set p = ABOVE_STEP2[c][s.h[c]];
    if (pVal < BOARD) p &= ~ABOVE_STEP1[c][pVal];
    if (HX && live(s, c) && oddCol(s, c)) p &= ~cell(c, HX - 1);
    return p;
}
static inline Set nextCells(const State& s, int c) { return s.h[c] < BOARD ? cell(c, s.h[c]) : 0; }
static inline Set coveredCells(const State& s) {
    // r <= h[c]: covered iff r > 0 && (B & cell(c, r-1)), which is (B << 1) & V_BOARD!
    // Wait: for r > h[c]: covered always = ABOVE_STRICT[c][h[c]]!
    // And for r <= h[c], since B has stones only at rows < h[c], (B << 1) has bits only at rows 1..h[c]!
    Set k = (s.B << 1) & V_BOARD;
    for (int c = 0; c < 7; c++) k |= ABOVE_STRICT[c][s.h[c]];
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

static bool plan(const State& s, Set bc, const int* pVals) {
    if (!bc) return false; // Fast skip: plan requires either a frozen poison or an even-col mine
    Set ow[7], U[7]; unsigned odd = 0, frz = 0;
    for (int c = 0; c < 7; c++) {
        ow[c] = own(s, bc, c, pVals[c]);
        U[c] = ABOVE_STEP1[c][s.h[c]];
        if (HX) U[c] &= ~cell(c, HX - 1);
        if (live(s, c) && oddCol(s, c)) { odd |= 1u << c; if (pVals[c] < 99) frz |= 1u << c; }
    }
    Set P = s.W, V = s.W, C = coveredCells(s);
    for (int c = 0; c < 7; c++) { P |= ow[c]; V |= ow[c] & nextCells(s, c); }
    if (frz && !can(P, V, C))
        for (int m = 0; m < 7; m++) if (frz >> m & 1)
            if (tempo(odd & ~frz, frz & ~(1u << m), P, V, U, C, s)) return true;
    for (int m = 0; m < 7; m++) if (s.f[m] == OPEN && s.h[m] < CAP && (s.h[m] & 1) == 0) {
        int h = s.h[m], y = -1;
        uint32_t colBc = (uint32_t)((bc >> (STRIDE * m)) & 0x1FFFF);
        if (!colBc) continue;
        for (int r = h + 2; r < LOW; r += 2) if (colBc >> r & 1) { y = r; break; }
        if (y < 0 || pVals[m] < y) continue;
        Set Q = s.W, VV = s.W, mine = cell(m, y - 1), Um = 0;
        for (int r = h; r <= y - 2; r += 2) mine |= cell(m, r);
        for (int r = h; r < y; r++) Um |= cell(m, r);
        for (int c = 0; c < 7; c++) if (c != m) { Q |= ow[c]; VV |= ow[c] & nextCells(s, c); }
        Q |= mine; VV |= mine & (cell(m, h) | cell(m, h + 1));
        Set C2 = C & ~cell(m, y - 1);
        if (can(Q, VV, C2)) continue;
        Set U2[7]; memcpy(U2, U, sizeof U); U2[m] = Um;
        if (tempo((odd & ~frz) | (1u << m), frz, Q, VV, U2, C2, s)) return true;
    }
    return false;
}

static inline void drop(State& s, int c, int who) { (who ? s.W : s.B) |= cell(c, s.h[c]); s.h[c]++; }

struct EvalInfo {
    int status; // 0 = lost, 1 = proved leaf, 2 = internal
    Set bc;
    int numActs;
    int acts[14];
    bool sym;
};

static EvalInfo evalState(const State& s) {
    EvalInfo info; info.status = 0; info.bc = 0; info.numActs = 0; info.sym = false;
    for (int c = 0; c < 7; c++) {
        bool filled = FILL && s.f[c] == CLOSED;
        if (filled) { if (s.h[c] != FILL) return info; continue; }
        if (s.h[c] > CAP + (HX ? 0 : 1)) return info;
        if ((s.f[c] == CLOSED || s.f[c] == FLIPPED) && (s.h[c] & 1) == 0) return info;
    }
    if (realFour(s.B)) return info;
    Set bc = blackCells(s);
    info.bc = bc;
    int pVals[7];
    for (int c = 0; c < 7; c++) pVals[c] = poison(s, bc, c);

    Set WP = s.W, WV = s.W, CV = coveredCells(s);
    for (int c = 0; c < 7; c++) if (sealedCol(s, c)) {
        Set o = own(s, bc, c, pVals[c]);
        WP |= o; WV |= o & nextCells(s, c);
    }
    if (can(WP, WV, CV)) return info;
    int thr = 0;
    for (int c = 0; c < 7; c++) if (!sealedCol(s, c)) {
        Set x = cell(c, s.h[c]);
        if (can(WP | x, WV | x, CV)) return info;
        if (bc & x) thr++;
    }
    if (HX) {
        for (int c = 0; c < 7; c++)
            if (sealedCol(s, c) && live(s, c) && oddCol(s, c) && s.h[c] < HX && pVals[c] == 99 &&
                can(WP | cell(c, HX - 1), WV | (s.h[c] == HX - 1 ? cell(c, HX - 1) : 0), CV))
                return info;
    }
    if (thr >= 2 || plan(s, bc, pVals)) { info.status = 1; return info; }

    State ms = mirrored(s);
    info.sym = (keyOf(s) == keyOf(ms));
    int totalActs = 0;
    for (int a = 0; a < 14; a++) {
        int c = a % 7; bool legal;
        if (a < 7) legal = !sealedCol(s, c);
        else legal = sealedCol(s, c) && live(s, c) && oddCol(s, c) && pVals[c] == 99 && !(HX && s.h[c] >= HX);
        if (!legal) continue;
        totalActs++;
        if (info.sym && c > 3) continue;
        info.acts[info.numActs++] = a;
    }
    if (!totalActs) return info;
    info.status = 2;
    return info;
}

static inline int mirrorAct(int a) { return (a < 7 ? 0 : 7) + (6 - (a % 7)); }
static inline uint8_t mirrorMask(uint8_t m) {
    uint8_t r = 0; for (int d = 0; d < 7; d++) if (m >> d & 1) r |= (1u << (6 - d)); return r;
}

static const uint32_t INF = 1000000000u;
static inline uint32_t addSat(uint32_t a, uint32_t b) {
    if (a >= INF || b >= INF) return INF;
    uint64_t s = (uint64_t)a + b;
    return s >= INF ? INF : (uint32_t)s;
}

struct TTEntry { uint32_t pn, dn; uint8_t solvedTag; };
struct ProofRecord { uint8_t r[14]; uint8_t m[14]; };

static unordered_map<Key, TTEntry, KH> tt;
static unordered_map<Key, ProofRecord, KH> proofMap;
static uint64_t gNodes = 0, gMaxNodes = 50000000ULL;
static int gSealMode = 1; // 0 = no explicit seals, 1 = poisonMask only, 2 = poison + edgeEven, 3 = all single-col
static bool gAborted = false;

static inline Key getCanon(const State& s, bool& isMir) {
    Key k1 = keyOf(s), k2 = keyOf(mirrored(s));
    if (less_(k2, k1)) { isMir = true; return k2; }
    isMir = false; return k1;
}

struct BlackMove {
    uint8_t r, m;
    State next;
    Key nextCanon;
    int evalStatus;
    int nextActs;
};

static bool genBlackMoves(const State& s, int a, vector<BlackMove>& out) {
    out.clear();
    int c = a % 7;
    State t = s; int fresh = -1;
    if (a < 7) {
        drop(t, c, 1);
        if (!HX && t.h[c] == CAP) fresh = c;
    } else {
        t.f[c] = CLOSED;
        if (FILL) for (int r = s.h[c]; r < FILL; r++) drop(t, c, (r - s.h[c]) % 2 ? 0 : 1);
    }
    bool open[7]; Set b2 = blackCells(t);
    for (int d = 0; d < 7; d++) {
        open[d] = (t.f[d] == OPEN && (t.h[d] < CAP || d == fresh));
        if (open[d] && (b2 & cell(d, t.h[d]))) return true;
    }

    static const int colOrder[7] = {3, 2, 4, 1, 5, 0, 6};
    int candR[14], nCandR = 0;
    for (int i = 0; i < 7; i++) { int d = colOrder[i]; if (open[d]) candR[nCandR++] = d; }
    for (int i = 0; i < 7; i++) {
        int d = colOrder[i];
        if (!open[d] && live(t, d) && oddCol(t, d) && sealedCol(t, d) && !(HX && t.h[d] >= HX))
            candR[nCandR++] = 7 + d;
    }

    Key seenKeys[128]; int nSeen = 0;
    auto tryAdd = [&](const State& base, uint8_t r, uint8_t m) -> bool {
        State u = base;
        for (int d = 0; d < 7; d++) if (m >> d & 1) {
            if (u.f[d] != OPEN) return false;
            u.f[d] = SEALED;
        }
        bool mir; Key ck = getCanon(u, mir);
        auto it = tt.find(ck);
        if (it != tt.end()) {
            if (it->second.pn == 0) {
                out.clear();
                out.push_back(BlackMove{r, m, u, ck, 1, 0});
                return true;
            }
            if (it->second.dn == 0) return false;
            for (int i = 0; i < nSeen; i++) if (seenKeys[i] == ck) return false;
            if (nSeen < 128) seenKeys[nSeen++] = ck;
            out.push_back(BlackMove{r, m, u, ck, 2, 1});
            return false;
        }
        EvalInfo ei = evalState(u);
        if (ei.status == 0) return false;
        if (ei.status == 1) {
            out.clear();
            out.push_back(BlackMove{r, m, u, ck, 1, 0});
            return true;
        }
        for (int i = 0; i < nSeen; i++) if (seenKeys[i] == ck) return false;
        if (nSeen < 128) seenKeys[nSeen++] = ck;
        out.push_back(BlackMove{r, m, u, ck, 2, ei.numActs});
        return false;
    };

    for (int ri = 0; ri < nCandR; ri++) {
        int r = candR[ri];
        State u = t;
        if (r < 7) drop(u, r, 0);
        else u.f[r - 7] = FLIPPED;

        if (tryAdd(u, (uint8_t)r, 0)) return false;

        if (gSealMode >= 1) {
            Set bcU = blackCells(u);
            uint8_t poisonMask = 0, safeEvenMask = 0;
            for (int d = 0; d < 7; d++) {
                if (u.f[d] == OPEN && u.h[d] < CAP) {
                    if (oddCol(u, d) && poison(u, bcU, d) < 99) poisonMask |= (1u << d);
                    if ((u.h[d] & 1) == 0) safeEvenMask |= (1u << d);
                }
            }
            if (poisonMask && tryAdd(u, (uint8_t)r, poisonMask)) return false;
            if (gSealMode >= 2) {
                uint8_t edgeEven = safeEvenMask & ((1u << 0) | (1u << 6));
                if (edgeEven && edgeEven != poisonMask) {
                    if (tryAdd(u, (uint8_t)r, edgeEven)) return false;
                    if (poisonMask && tryAdd(u, (uint8_t)r, (uint8_t)(edgeEven | poisonMask))) return false;
                }
            }
            if (gSealMode >= 3) {
                for (int d = 0; d < 7; d++) {
                    if (u.f[d] == OPEN && u.h[d] < CAP) {
                        uint8_t sm = (uint8_t)(1u << d);
                        if (sm != poisonMask && tryAdd(u, (uint8_t)r, sm)) return false;
                    }
                }
            }
        }
    }
    return false;
}

static inline void lookupPN(const Key& ck, int nextActs, uint32_t& pn, uint32_t& dn) {
    auto it = tt.find(ck);
    if (it != tt.end()) { pn = it->second.pn; dn = it->second.dn; return; }
    pn = (uint32_t)max(1, nextActs);
    dn = 1;
}

static void dfpn(const State& sIn, uint32_t th_pn, uint32_t th_dn) {
    if (gAborted) return;
    bool isMir = false;
    Key ck = getCanon(sIn, isMir);
    State s = isMir ? mirrored(sIn) : sIn;

    auto it = tt.find(ck);
    if (it != tt.end()) {
        if (it->second.pn == 0 || it->second.dn == 0 || it->second.pn >= th_pn || it->second.dn >= th_dn)
            return;
    }

    if (++gNodes > gMaxNodes) { gAborted = true; return; }

    EvalInfo ei = evalState(s);
    if (ei.status == 0) { tt[ck] = TTEntry{INF, 0, 0}; return; }
    if (ei.status == 1) { tt[ck] = TTEntry{0, INF, 1}; return; }

    struct AndBranch { int a; bool imm; vector<BlackMove> moves; };
    vector<AndBranch> branches;
    branches.reserve(ei.numActs);

    for (int i = 0; i < ei.numActs; i++) {
        AndBranch br;
        br.a = ei.acts[i];
        br.imm = genBlackMoves(s, br.a, br.moves);
        if (!br.imm && br.moves.empty()) {
            tt[ck] = TTEntry{INF, 0, 0};
            return;
        }
        branches.push_back(std::move(br));
    }

    while (!gAborted) {
        uint32_t sum_pn = 0, min_dn = INF, min2_dn = INF;
        int best_i = -1, best_j_for_best_i = -1;
        uint32_t best_t_pn = 0, best_t_dn = INF;
        uint32_t best_s_pn2 = INF, best_s_dn = 0;

        for (int i = 0; i < (int)branches.size(); i++) {
            const auto& br = branches[i];
            uint32_t t_pn = 0, t_dn = INF;
            int bj = -1;
            uint32_t s_pn1 = INF, s_pn2 = INF, s_dn1 = 0;
            if (!br.imm) {
                t_pn = INF; t_dn = 0;
                for (int j = 0; j < (int)br.moves.size(); j++) {
                    uint32_t cpn, cdn;
                    if (br.moves[j].evalStatus == 1) { cpn = 0; cdn = INF; }
                    else lookupPN(br.moves[j].nextCanon, br.moves[j].nextActs, cpn, cdn);
                    t_dn = addSat(t_dn, cdn);
                    if (cpn < s_pn1 || (cpn == s_pn1 && cdn > s_dn1)) {
                        s_pn2 = s_pn1; s_pn1 = cpn; s_dn1 = cdn; bj = j;
                    } else if (cpn < s_pn2) {
                        s_pn2 = cpn;
                    }
                }
                t_pn = s_pn1;
            }
            if (t_dn == 0) { tt[ck] = TTEntry{INF, 0, 0}; return; }
            sum_pn = addSat(sum_pn, t_pn);
            if (t_pn > 0) {
                if (t_dn < min_dn || (t_dn == min_dn && t_pn > best_t_pn)) {
                    min2_dn = min_dn; min_dn = t_dn;
                    best_i = i; best_t_pn = t_pn; best_t_dn = t_dn;
                    best_j_for_best_i = bj;
                    best_s_pn2 = s_pn2; best_s_dn = s_dn1;
                } else if (t_dn < min2_dn) {
                    min2_dn = t_dn;
                }
            }
        }

        if (sum_pn == 0) {
            ProofRecord pr;
            memset(&pr, 255, sizeof pr);
            for (const auto& br : branches) {
                if (br.imm) continue;
                bool found = false;
                for (const auto& mv : br.moves) {
                    uint32_t cpn = 1, cdn = 1;
                    if (mv.evalStatus == 1) cpn = 0;
                    else lookupPN(mv.nextCanon, mv.nextActs, cpn, cdn);
                    if (cpn == 0) { pr.r[br.a] = mv.r; pr.m[br.a] = mv.m; found = true; break; }
                }
                if (!found) { fprintf(stderr, "INTERNAL ERROR: missing proved move\n"); exit(1); }
            }
            tt[ck] = TTEntry{0, INF, 2};
            proofMap[ck] = pr;
            return;
        }

        if (sum_pn >= th_pn || min_dn >= th_dn) {
            tt[ck] = TTEntry{sum_pn, min_dn, 0};
            return;
        }

        uint32_t other_pn = sum_pn - best_t_pn;
        uint32_t t_th_pn = (th_pn >= INF) ? INF : (th_pn - other_pn);
        uint32_t t_th_dn = min(th_dn, addSat(min2_dn, max(1u, min2_dn >> 2)));

        uint32_t s_th_pn = min(t_th_pn, addSat(best_s_pn2, max(1u, best_s_pn2 >> 2)));
        uint32_t other_dn = best_t_dn - best_s_dn;
        uint32_t s_th_dn = (t_th_dn >= INF) ? INF : (t_th_dn - other_dn);

        dfpn(branches[best_i].moves[best_j_for_best_i].next, s_th_pn, s_th_dn);
    }
}

static unordered_set<Key, KH> serSeen;
static vector<uint8_t> outStream;
static uint64_t serStates = 0, serLeaves = 0, serNodes = 0;

static void serializeVisit(const State& s) {
    bool isMir = false;
    Key ck = getCanon(s, isMir);
    if (!serSeen.insert(ck).second) return;
    serStates++;

    EvalInfo ei = evalState(s);
    if (ei.status == 0) { fprintf(stderr, "SERIALIZE ERROR: unsafe state!\n"); exit(1); }
    if (ei.status == 1) { outStream.push_back('L'); serLeaves++; return; }
    auto pit = proofMap.find(ck);
    if (pit == proofMap.end()) { fprintf(stderr, "SERIALIZE ERROR: unproved state!\n"); exit(1); }
    const ProofRecord& pr = pit->second;

    outStream.push_back('N');
    serNodes++;
    vector<State> next;
    for (int i = 0; i < ei.numActs; i++) {
        int a = ei.acts[i], c = a % 7;
        State t = s; int fresh = -1;
        if (a < 7) { drop(t, c, 1); if (!HX && t.h[c] == CAP) fresh = c; }
        else { t.f[c] = CLOSED; if (FILL) for (int r = s.h[c]; r < FILL; r++) drop(t, c, (r - s.h[c]) % 2 ? 0 : 1); }
        bool open[7]; Set b2 = blackCells(t); bool imm = false;
        for (int d = 0; d < 7; d++) {
            open[d] = (t.f[d] == OPEN && (t.h[d] < CAP || d == fresh));
            if (open[d] && (b2 & cell(d, t.h[d]))) imm = true;
        }
        if (imm) continue;

        int canonA = isMir ? mirrorAct(a) : a;
        uint8_t r = pr.r[canonA], m = pr.m[canonA];
        if (r == 255) { fprintf(stderr, "SERIALIZE ERROR: missing reply\n"); exit(1); }
        if (isMir) { r = (uint8_t)mirrorAct(r); m = mirrorMask(m); }
        outStream.push_back(r);
        outStream.push_back(m);
        if (r < 7) drop(t, r, 0);
        else t.f[r - 7] = FLIPPED;
        for (int d = 0; d < 7; d++) if (m >> d & 1) t.f[d] = SEALED;
        next.push_back(t);
    }
    for (const State& nt : next) serializeVisit(nt);
}

int main(int ac, char** av) {
    if (ac < 5) {
        fprintf(stderr, "usage: solve_opening <history> <cap> <fixed:0|1> <out.c4e> [bFirst=-1] [sealMode=1] [maxNodes=20000000]\n");
        return 2;
    }
    string hist = av[1];
    CAP = atoi(av[2]);
    int fixed = atoi(av[3]);
    string outPath = av[4];
    int forceB = ac > 5 ? atoi(av[5]) : -1;
    gSealMode = ac > 6 ? atoi(av[6]) : 1;
    gMaxNodes = ac > 7 ? strtoull(av[7], nullptr, 10) : 20000000ULL;

    HX = fixed ? CAP : 0;
    FILL = fixed ? CAP : 0;
    BOARD = fixed ? CAP : ROWS;
    LOW = fixed ? CAP : CAP + 2;
    initMasks();

    State base; memset(&base, 0, sizeof base);
    for (size_t i = 0; i < hist.size(); i++) drop(base, hist[i] - '0', (int)(i % 2));

    auto t0 = chrono::steady_clock::now();
    vector<int> candB;
    if (forceB >= 0) candB.push_back(forceB);
    else candB = {3, 2, 4, 1, 5, 0, 6};

    int wonB = -1;
    for (int b : candB) {
        if (base.h[b] >= CAP) continue;
        State root = base;
        drop(root, b, 0);
        if (realFour(root.B)) continue;
        tt.clear(); proofMap.clear();
        tt.reserve(1 << 20);
        gNodes = 0; gAborted = false;
        fprintf(stderr, "Trying %s -> B%d (CAP=%d, %s, seal=%d, maxNodes=%llu)...\n",
                hist.c_str(), b, CAP, fixed ? "FIXED" : "UNIV", gSealMode, (unsigned long long)gMaxNodes);
        dfpn(root, INF, INF);
        bool mir; Key rck = getCanon(root, mir);
        auto it = tt.find(rck);
        if (!gAborted && it != tt.end() && it->second.pn == 0) {
            wonB = b;
            fprintf(stderr, "  PROVED %s -> B%d! visited=%llu tt=%zu\n",
                    hist.c_str(), b, (unsigned long long)gNodes, tt.size());
            break;
        } else {
            fprintf(stderr, "  %s %s -> B%d (visited=%llu tt=%zu)\n",
                    gAborted ? "ABORTED(budget)" : "DISPROVED",
                    hist.c_str(), b, (unsigned long long)gNodes, tt.size());
        }
    }

    if (wonB < 0) {
        fprintf(stderr, "FAILED to prove %s with CAP=%d fixed=%d\n", hist.c_str(), CAP, fixed);
        return 1;
    }

    State root = base;
    drop(root, wonB, 0);
    serSeen.clear(); outStream.clear(); serStates = serLeaves = serNodes = 0;

    outStream.push_back('C'); outStream.push_back('4'); outStream.push_back('E');
    outStream.push_back(fixed ? '3' : '2');
    for (int c = 0; c < 7; c++) outStream.push_back((uint8_t)CAP);
    outStream.push_back((uint8_t)HX);
    outStream.push_back(0); outStream.push_back(0);
    if (fixed) outStream.push_back((uint8_t)FILL);
    outStream.push_back((uint8_t)hist.size());
    for (char ch : hist) outStream.push_back((uint8_t)(ch - '0'));
    outStream.push_back(0);
    if (fixed) outStream.push_back(255);
    outStream.push_back((uint8_t)wonB);

    serializeVisit(root);

    FILE* f = fopen(outPath.c_str(), "wb");
    if (!f) { perror("fopen out"); return 2; }
    fwrite(outStream.data(), 1, outStream.size(), f);
    fclose(f);

    double sec = chrono::duration<double>(chrono::steady_clock::now() - t0).count();
    printf("SOLVED %s -> B%d (%s CAP=%d LOW=%d) : states=%llu (nodes=%llu leaves=%llu), bytes=%zu, time=%.2fs -> %s\n",
           hist.c_str(), wonB, fixed ? "FIXED" : "UNIV", CAP, LOW,
           (unsigned long long)serStates, (unsigned long long)serNodes, (unsigned long long)serLeaves,
           outStream.size(), sec, outPath.c_str());
    return 0;
}
