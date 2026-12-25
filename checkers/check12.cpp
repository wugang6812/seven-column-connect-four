// Stand-alone checker for C4EB certificates (one game history) and C4ED certificates (a list of positions) (repeatable block below, unknown height above, centre pairs).  It shares no code with the search engine; everything is decided from an explicit list of lines of four.
//   check12 cert.c4e LIST [LIST ..]        LIST = files written by check7 / check8 (second argument): positions with one free cell on top of the centre that these programs have just verified
//
// Centre pairs (this is what is new compared with check9).  Let the centre be untouched since the start: n = R+7+2k stones, k >= 0, on a board of even height H >= n+3.  If White now puts a stone on top of the
// centre, Black answers on top of it.  The board position then belongs to the same family with n+2 stones: the block is two rows longer (k+1), the other columns keep their stones.  A column that had not passed
// the block looks the same as before; in a column that had passed it the two rows above the block now belong to the block (they must continue its pattern) and the rest is two rows lower.  lowered() computes
// this position S'.  The file marks such an answer with the reply code 250, S' itself is examined like every other position, and at the end the program demands that
//      (a) S' is one of the positions proved in this very certificate   (used if n+2 <= H-3), and
//      (b) S' is in one of the LIST files, i.e. Black wins it with exactly one free centre cell   (used if n+2 = H-1).
// This is an induction over H-n: all claims of the certificate for (n+2,H) are known when those for (n,H) are proved, and inside one (n,H) the number of free cells falls with every move.
//
// Claim checked: Black (first player) wins from the given position on every board of even height H >= LOW = CAP+2; and, for every k >= 0, from the position in which the block is 2k rows longer
// (a centre column of n stones that has passed the block then has n+2k stones) on every board of even height H >= LOW+2k.
// Rows R..R+3 stand for a block of 4, 6, 8, ... rows (all columns have the same block).  Rows 0..R-1 lie below the block, rows R+4.. above it.  Columns are known exactly up to height CAP; a column that
// has reached CAP is answered from then on, exactly as a SEALED one, and nothing is assumed about the height of the board except that it is even and at least LOW: Black's own winning cells are only used
// below row LOW, White may own any row that the answering strategy leaves him, however high.
// Why T = 18 rows are enough for CAP <= 14: White puts stones freely only below row CAP, and in a column that is answered from height h on he owns single cells; the first of them (row h <= CAP) may lie on a stone of his
// own, every later one lies directly on a Black stone and is covered.  So every White cell above row CAP is covered, a harmful line has a cell on row CAP or lower, and reaches row CAP+3 <= 17 at most.
// Inside the block Black only ever answers directly above a White stone.  A column is "in the block" if its next free cell is
//    row R                                     : White owns rows R, R+2, .. of the block when he climbs, Black the others; White leaves the block with a stone in the first row above it
//    row R+1 on a Black answer in row R        : White owns rows R+1, R+3, .. ; Black's last answer is the first cell above the block; White leaves it with the second cell above it
// Late entry: Black may also put a free move into a column that waits at row R.  On the real board his stone then lies on an even row e of the block (counted from its first row), below it
// White owns the even rows and Black the odd ones, above it Black the even rows and White the odd ones.  The proof must cover three cases, and Black knows in which one he is:
//    e = 0            : nothing was climbed; the column now stands on a Black answer in row R, as above
//    e = above the block : White had climbed through the whole block; every cell is known and the column has left the block
//    e inside the block ("mixed" column): the cells of the block in this column count as White's (covered, never two in a row), and for Black only the following is used:
//         - the second cell of the block is his (lines below the upper end of the block);
//         - his stone in row e.  A line of four that lies wholly inside the block and meets this column in row e looks the same wherever e is, because every column that has
//           already passed the block repeats every two rows; it is examined in rows R..R+3 with e in the third row, together with such columns only.  Its missing cell then lies somewhere in the
//           middle of the block: White cannot get past it by climbing (had he passed it before, Black would have had four with this very stone), but he may own every cell of the block;
//         - once the column has left the block, its last even row of the block is Black's (lines that reach the upper end of the block).
//    The first cell above the block will be Black's, the next one is White's exit, as for the other columns that stand on a Black stone.
// Climbing without leaving the block changes nothing (such a position is the same state), but White may own those cells, so they are counted for him, and never for Black
// before White has left the block.  Every slanted line of four that meets the block meets at most one of the two parts outside, and the pattern of the block repeats every two rows,
// so the lines on the T-row board are exactly the lines that matter on the taller boards (lines wholly inside a longer block consist of covered cells or start at its first row).
//
// Shift rule.  A White cell is "covered" when the cell directly below it is certainly Black's at the moment White owns it.  White can never complete a slanted or horizontal line of four covered
// cells: the four cells directly below form a line too, they were filled earlier and they are all Black's, so the game was over before.
//
// Column flags: SEALED  (Black's choice) from now on Black answers every White stone in this column directly above it; if the height is odd one cell is left at the very top:
//               White may take it ("close") or Black may use the column for one free move ("flip").
//               FLIPPED: White may own any higher cell.   CLOSED: White has used the column up and Black has answered every other time, so the cells below row CAP are known; above, White owns the odd rows.
#include <cstdio>
#include <cstdlib>
#include <cstring>
#include <cstdint>
#include <vector>
#include <string>
#include <algorithm>
#include <unordered_set>
#include <unordered_map>
using namespace std;
typedef unsigned __int128 Set;
static const int T=18; static int CAP=0,LOW=0,R=0; static const int W17=18;
static inline Set cell(int c,int r){return (Set)1<<(c*W17+r);}
struct Line{Set s; bool vert,low;}; static vector<Line> LINES;
static vector<uint8_t> D; static size_t pos=0;
static void fail(const char*m){ printf("REJECTED at byte %zu: %s\n",pos,m); exit(1); }
static uint8_t rd(){ if(pos>=D.size()) fail("stream ends early"); return D[pos++]; }
enum{OPEN=0,CLOSED=1,FLIPPED=2,SEALED=3};
struct State{ Set B,W,X; int h[7],f[7]; bool mix[7]; };   // X: unknown cells
struct Key{uint64_t a,b,c,d; bool operator==(const Key&o)const{return a==o.a&&b==o.b&&c==o.c&&d==o.d;}};
struct KH{size_t operator()(const Key&k)const{uint64_t x=k.a*0x9E3779B97F4A7C15ull^(k.b+0x7F4A7C15)*0xC2B2AE3D27D4EB4Full^k.c*0x165667B19E3779F9ull^(k.d+77)*0xD6E8FEB86659FD93ull; x^=x>>29; x*=0xBF58476D1CE4E5B9ull; return x^(x>>32);}};
static unordered_set<Key,KH> seen; static vector<State> owed,all; static uint64_t nPair=0; static uint64_t nLeaf=0,nNode=0,nStatic=0,nDouble=0,nReply=0,nImm=0,nTempo=0,nJump=0,nEnter=0; static int maxDepth=0;
static bool realFour(Set x){ for(auto&l:LINES) if((x&l.s)==l.s) return true; return false; }
static bool can(Set P,Set V,Set C){ for(auto&l:LINES){ Set t=l.vert?V:P; if((t&l.s)==l.s&&(l.vert||(C&l.s)!=l.s)) return true; } return false; }  // P: cells for slanted/horizontal lines, V: for vertical lines, C: covered cells
static bool flat(Set P,Set C){ for(auto&l:LINES) if(!l.vert&&(P&l.s)==l.s&&(C&l.s)!=l.s) return true; return false; }
static bool inBlock(const State&s,int c){ return s.f[c]==OPEN&&(s.h[c]==R||(s.h[c]==R+1&&((s.B|s.X)&cell(c,R)))); }
static bool answered(const State&s,int c){ return s.f[c]!=OPEN||s.h[c]>=CAP||inBlock(s,c); }   // no free play here: Black only answers above
static bool live(const State&s,int c){ return (s.f[c]==OPEN||s.f[c]==SEALED)&&s.h[c]<T; }
static bool oddCol(const State&s,int c){ return s.h[c]%2==1; }                                  // T is even: odd height = odd number of free cells
static Set above(const State&s,int c,int step,int top){ Set p=0; for(int r=s.h[c];r<top;r+=step) p|=cell(c,r); return p; }
static Set rowsFrom(int a,int b){ Set p=0; for(int c=0;c<7;c++) for(int r=max(a,0);r<min(b,T);r++) p|=cell(c,r); return p; }   // rows a..b-1
static Set completes(Set black){ Set z=0; for(auto&l:LINES){ Set m=l.s&~black; if(m&&(m&(m-1))==0) z|=m; } return z; }           // cells that complete a line whose three other cells are in `black`
struct Cells{ Set all,low,now; };  // Black's winning cells.  now: their row on the real board is known, so they count as immediate threats; low: they lie at the lower end of the block (or below it) on every board
static Cells blackCells(const State&s){ Set occ=s.B|s.W|s.X,x=0; Cells k; bool any=false; for(int c=0;c<7;c++) if(s.mix[c]){ any=true; for(int r=R;r<R+4;r++) x|=cell(c,r); }
  const Set lower=rowsFrom(0,R+4),blk=rowsFrom(R,R+4); Set second=0,third=0,passed=0,mid=0; for(int c=0;c<7;c++){ if(s.h[c]>=R+5){ for(int r=R;r<R+4;r++) passed|=cell(c,r); if(s.mix[c]) third|=cell(c,R+2); } if(s.mix[c]) second|=cell(c,R+1); }
  k.all=k.now=completes(s.B); k.low=completes((s.B&lower)|second)&lower;
  if(any){ for(int c=0;c<7;c++) if(s.mix[c]) mid|=completes((s.B&passed)|cell(c,R+2))&blk; Set up=completes((s.B&rowsFrom(R+1,T))|third); k.now|=k.low|(up&~blk); k.all|=k.low|mid|up; }
  occ|=x; Set high=0; for(int c=0;c<7;c++) for(int r=LOW;r<T;r++) high|=cell(c,r); occ|=high; k.all&=~occ; k.low&=~occ; k.now&=~occ; return k; }
static int poison(const State&s,Set bc,int c){ if(!live(s,c)) return 99; for(int y=s.h[c]+1;y<T;y+=2) if(bc&cell(c,y)) return y; return 99; }
// cells that White may own above the known part of column c while Black only answers; final: as part of a finished plan (White may also leave the block)
static Set own(const State&s,const Cells&k,int c,bool final){ if(s.f[c]==CLOSED){ Set p=0; for(int r=s.h[c];r<T;r++) if(r%2) p|=cell(c,r); return p; } if(s.f[c]==FLIPPED) return above(s,c,1,T); // a Black winning cell inside the block that belongs to a line reaching above the block sits higher up on a taller board, so it does not protect the lower end of the block
  int any=poison(s,k.all,c),low=any<R+4?poison(s,k.low,c):any; Set p=above(s,c,2,min(low,min(R+4,T))); if(any>=R+4&&!(inBlock(s,c)&&!final)) p|=above(s,c,2,min(any,T)); if(s.mix[c]) p|=above(s,c,1,R+4); return p; }
static Set nextCell(const State&s,int c){ return s.h[c]<T&&!(s.mix[c]&&s.h[c]<R+4)?cell(c,s.h[c]):0; }   // cells that can complete a vertical line
static Set coveredCells(const State&s){ Set k=0; for(int c=0;c<7;c++) for(int r=0;r<T;r++) if(r>s.h[c]||(r>0&&(s.B&cell(c,r-1)))||(s.mix[c]&&r>R&&r<R+4)) k|=cell(c,r); return k; }
static bool canLeave(const State&s,Set bc,int c,int&target){ if(!inBlock(s,c)) return false; int h=s.h[c]; target=h==R?R+4:R+5; for(int y=h+1;y<target;y+=2) if(bc&cell(c,y)) return false; return true; }
// Plan with an open column m whose winning cell lies in the first row above the block (y == R+4): White's last stone there, in the top row of the block, may stand on a White stone, so slanted lines that lie
// wholly inside the block and end in that stone count.  On a block that is 2k rows longer (k >= 1) the lowest cell of such a line is row R+2k; the model shows row R instead.  In a column that stands on a Black
// answer in row R and has been flipped inside the block White may own that row, although the model has a Black stone in row R.  RowR[c] holds this cell for the columns concerned, UP the cells in force.
static Set UP=0,RowR[7];
static bool canUp(Set P,Set E,Set C){ if(!E) return false; const Set Pu=P|E,Cu=C|E; for(auto&l:LINES){ if(l.vert||(l.s&E)==0) continue; bool up=true; for(int c=0;c<7&&up;c++) for(int r=0;r<R;r++) if(l.s&cell(c,r)) up=false; if(up&&(Pu&l.s)==l.s&&(Cu&l.s)!=l.s) return true; } return false; }
static bool tempo(unsigned both,unsigned bo,Set P0,Set V0,const Set*U,Set C,const State&s){ for(int w=0;w<7;w++) if(both>>w&1){ unsigned rest=both&~(1u<<w); bool ok=false; Set P=P0,V=V0; if(can(P,V,C)) return false; if(canUp(P,UP,C)) return false; for(int f=0;f<7&&!ok;f++) if((rest|bo)>>f&1){ Set Q=P|U[f]; const Set sv=UP; UP|=RowR[f]; if(!flat(Q,C)&&!canUp(Q,UP,C)&&tempo(rest&~(1u<<f),bo&~(1u<<f),Q,V,U,C,s)) ok=true; UP=sv; } if(!ok) return false; } return true; }
static bool plan(const State&s,const Cells&k){ // Black now answers in the same column everywhere and waits for White to run out of moves
  const Set bc=k.all; UP=0; for(int c=0;c<7;c++) RowR[c]=0; Set ow[7],U[7]; unsigned odd=0,frz=0; for(int c=0;c<7;c++){ ow[c]=own(s,k,c,true); U[c]=above(s,c,1,T); if(live(s,c)&&oddCol(s,c)){ odd|=1u<<c; if(poison(s,bc,c)<99) frz|=1u<<c; } }
  Set P=s.W|s.X,V=s.W,C=coveredCells(s); for(int c=0;c<7;c++){ P|=ow[c]; V|=ow[c]&nextCell(s,c); }
  if(frz&&!can(P,V,C)) for(int m=0;m<7;m++) if(frz>>m&1) if(tempo(odd&~frz,frz&~(1u<<m),P,V,U,C,s)) return true;
  for(int m=0;m<7;m++) if(!answered(s,m)&&s.h[m]%2==0){ int h=s.h[m],y=-1; for(int r=h+2;r<T;r+=2) if((bc&cell(m,r))&&!(r>=R&&r<R+4)){y=r;break;} if(y<0||poison(s,bc,m)<y) continue; Set Q=s.W|s.X,VV=s.W,mine=cell(m,y-1),Um=0; for(int r=h;r<=y-2;r+=2) mine|=cell(m,r); for(int r=h;r<y;r++) Um|=cell(m,r); for(int c=0;c<7;c++) if(c!=m){ Q|=ow[c]; VV|=ow[c]&nextCell(s,c); } Q|=mine; VV|=mine&(cell(m,h)|cell(m,h+1)); Set C2=C&~cell(m,y-1); /* row y-1 may lie on a White stone */ if(can(Q,VV,C2)) continue; Set U2[7]; memcpy(U2,U,sizeof U); U2[m]=Um; UP=0; for(int c=0;c<7;c++){ RowR[c]=(y==R+4&&c!=m&&s.h[c]==R+1&&(s.B&cell(c,R)))?cell(c,R):(Set)0; if(s.f[c]==FLIPPED) UP|=RowR[c]; } if(canUp(Q,UP,C2)) continue; if(tempo((odd&~frz)|(1u<<m),frz,Q,VV,U2,C2,s)) return true; }
  return false; }
static Key keyOf(const State&s){ Key k; k.a=k.b=k.c=0; const Set M=((Set)1<<W17)-1; for(int i=0;i<7;i++){ uint64_t v=(uint64_t)((s.B>>(W17*i))&M); if(i<3) k.a=k.a<<W17|v; else if(i<6) k.b=k.b<<W17|v; else k.c=v; } k.d=0; for(int i=0;i<7;i++) k.d=k.d<<8|(uint64_t)(s.h[i]*8+s.f[i]*2+s.mix[i]); return k; }
static State mirrored(const State&s){ const Set M=((Set)1<<W17)-1; State t=s; t.B=t.W=t.X=0; for(int c=0;c<7;c++){ t.X|=((s.X>>(W17*c))&M)<<(W17*(6-c)); t.mix[6-c]=s.mix[c]; t.B|=((s.B>>(W17*c))&M)<<(W17*(6-c)); t.W|=((s.W>>(W17*c))&M)<<(W17*(6-c)); t.h[6-c]=s.h[c]; t.f[6-c]=s.f[c]; } return t; }
static bool less_(const Key&x,const Key&y){ return x.a!=y.a?x.a<y.a:x.b!=y.b?x.b<y.b:x.c!=y.c?x.c<y.c:x.d<y.d; }
static void drop(State&s,int c,int who){ if(s.h[c]>=T) fail("column overflow"); (who?s.W:s.B)|=cell(c,s.h[c]); s.h[c]++; }
static void climb(State&t,int c,int last){ int h=t.h[c]; for(int r=h;r<=last;r++){ if(t.mix[c]&&r<R+4){ t.X|=cell(c,r); t.h[c]++; } else drop(t,c,(r-h)%2?0:1); } }   // White climbs up to row `last`, Black answers each stone
// The position after White's stone and Black's answer on top of the untouched centre, described with a block that is two rows longer; false if a column does not fit
static bool lowered(const State&s,State&t){ if(s.f[3]!=OPEN||s.h[3]!=R+7) return false; t=s; const int A=R+4; auto who=[&](int c,int r){ return r>=s.h[c]?0:(s.B&cell(c,r))?1:(s.W&cell(c,r))?2:3; };   // 0 empty, 1 Black, 2 White, 3 unknown
  if(s.mix[3]||who(3,R)!=1||who(3,A)!=1||who(3,A+1)!=2||who(3,A+2)!=1) return false;            // the centre itself must continue the pattern of the block (it does if it is untouched since the start)
  for(int c=0;c<7;c++) if(c!=3){ const int h=s.h[c]; const bool onBlack=h>R&&((s.B|s.X)&cell(c,R)); if(s.f[c]!=CLOSED&&h<=R+1) continue; if(h<A+2) return false;
    if(who(c,A)!=(onBlack?1:2)||who(c,A+1)!=(onBlack?2:1)) return false;                         // the two rows must continue the pattern of the block
    for(int r=A;r<T;r++) t.B&=~cell(c,r),t.W&=~cell(c,r);
    if(s.f[c]==CLOSED){ t.h[c]=max(h-2,CAP); for(int r=A;r<t.h[c];r++){ int x=r+2<h?who(c,r+2):r%2?2:1; (x==1?t.B:t.W)|=cell(c,r); } continue; }   // closed: every cell is known, White owns the odd rows higher up
    if(onBlack&&who(c,A+2)!=1) return false;
    t.h[c]=h-2; if(h-2==A+(onBlack?1:0)){ t.h[c]=onBlack?R+1:R; for(int r=t.h[c];r<A;r++) t.B&=~cell(c,r),t.W&=~cell(c,r),t.X&=~cell(c,r); }   // it stands at the upper end of the longer block: that is "in the block"
    else for(int r=A;r<h-2;r++) (who(c,r+2)==1?t.B:t.W)|=cell(c,r);
    if(h>=CAP&&s.f[c]==OPEN) t.f[c]=SEALED; }                                                      // above row CAP further pairs may have been played: from now on the column is only answered
  return true; }
static int ONLY=255; // first position: only this White action is claimed
static void visit(const State&s,int depth){ int only=ONLY; ONLY=255;
  if(only==255&&!seen.insert(min(keyOf(s),keyOf(mirrored(s)),less_)).second) return; if(depth>maxDepth) maxDepth=depth; if(only==255) all.push_back(s);
  for(int c=0;c<7;c++){ if(s.f[c]==FLIPPED&&s.h[c]%2==0) fail("tempo flag on an even column"); if(s.f[c]==CLOSED&&s.h[c]<CAP) fail("closed column with unknown cells below the cap"); if(s.h[c]>CAP+1) fail("column too high"); if(s.f[c]==OPEN&&s.h[c]>R+1&&s.h[c]<=R+4) fail("position inside the block"); if(s.f[c]==OPEN&&s.h[c]==R+1&&!((s.B|s.X)&cell(c,R))) fail("White stone at the start of the block"); }
  Cells k=blackCells(s); Set bc=k.all,WP=s.W|s.X,WV=s.W,CV=coveredCells(s); for(int c=0;c<7;c++) if(answered(s,c)){ Set o=own(s,k,c,false); WP|=o; WV|=o&nextCell(s,c); }
  if(realFour(s.B)) fail("black already has four"); if(can(WP,WV,CV)) fail("white may complete a line in answered columns");
  int thr=0; for(int c=0;c<7;c++){ int g; if(!answered(s,c)){ Set x=cell(c,s.h[c]); if(can(WP|x,WV|x,CV)) fail("white wins at once"); if(k.now&x) thr++; } else if(canLeave(s,bc,c,g)){ if(can(WP|cell(c,g),WV,CV)) fail("white wins with the stone that leaves the block"); } }
  uint8_t tag=only==255?rd():'N';
  if(tag=='L'){ nLeaf++; if(thr>=2){nDouble++;return;} if(!plan(s,k)) fail("leaf not justified"); nStatic++; return; }
  if(tag!='N') fail("bad tag"); nNode++; State ms=mirrored(s); bool sym=keyOf(s)==keyOf(ms); int acts=0; vector<State> next;
  for(int a=0;a<21;a++){ int c=a%7,kind=a/7,target=0,late=-1; State t=s; int fresh=-1; bool legal;
    if(kind==0) legal=!answered(s,c); else if(kind==1) legal=(s.f[c]==SEALED||(s.f[c]==OPEN&&s.h[c]>=CAP))&&oddCol(s,c)&&poison(s,bc,c)==99; else legal=canLeave(s,bc,c,target);
    if(!legal) continue; acts++; if(only!=255){ if(a!=only) continue; } else if(sym&&c>3) continue;
    if(kind==0){ drop(t,c,1); if(t.h[c]==R||t.h[c]==CAP) fresh=c; }
    else if(kind==1){ if(t.h[c]<CAP) climb(t,c,CAP-1); t.f[c]=CLOSED; }      // White used the column up; Black answered every other time
    else { climb(t,c,target); nJump++; if(t.h[c]==CAP) fresh=c; }                                    // White climbed through the block and has just left it
    bool open[7]; Set b2=blackCells(t).now; bool imm=false; for(int d=0;d<7;d++){ open[d]=t.f[d]==OPEN&&(t.h[d]<CAP||d==fresh)&&(!inBlock(t,d)||d==fresh); if(open[d]&&(b2&cell(d,t.h[d]))) imm=true; }
    if(realFour(t.B)) fail("black four inside the block was not noticed");
    if(imm){nImm++;continue;}
    int r=rd(),m=rd(); nReply++;
    if(r==250){ State low; if(kind!=0||c!=3||m!=0||!lowered(s,low)) fail("answer on top of the centre does not fit"); owed.push_back(low); nPair++; if(!(keyOf(low)==keyOf(s))) next.push_back(low); continue; }
    if(r<7){ if(!open[r]) fail("reply in a column that is not open"); drop(t,r,0); }
    else if(r<14){ int d=r-7; if(open[d]||!live(t,d)||!oddCol(t,d)||!(t.f[d]==SEALED||(t.f[d]==OPEN&&t.h[d]>=CAP)||inBlock(t,d))) fail("illegal tempo move"); t.f[d]=FLIPPED; nTempo++; }
    else if(r<21){ int d=r-14; if(open[d]||!inBlock(t,d)||t.h[d]!=R) fail("illegal late entry"); late=d; nEnter++; }
    else fail("bad reply code");
    for(int d=0;d<7;d++) if(m>>d&1){ if(t.f[d]!=OPEN) fail("sealing a column twice"); t.f[d]=SEALED; }
    if(late<0){ next.push_back(t); continue; }
    State p=t; drop(p,late,0); if(!realFour(p.B)) next.push_back(p);                                                   // the entry lies in the first row of the block
    p=t; climb(p,late,R+3); drop(p,late,0); if(!realFour(p.B)) next.push_back(p);                                       // right above the block
    p=t; p.X|=cell(late,R); p.h[late]++; p.mix[late]=true; next.push_back(p); }                                         // strictly inside the block
  if(!acts) fail("white is never forced to lose here");
  for(const State&t:next) visit(t,depth+1); }
// Black's promise to answer in a column only makes his task harder, and a sealed column stands for more board positions, so a claim with more sealed columns covers one with fewer
static Key loose(State s,unsigned&sealed){ State m=mirrored(s); unsigned a=0,b=0; for(int c=0;c<7;c++){ if(s.f[c]==SEALED){ a|=1u<<c; s.f[c]=OPEN; } if(m.f[c]==SEALED){ b|=1u<<c; m.f[c]=OPEN; } } Key x=keyOf(s),y=keyOf(m); if(less_(y,x)){ sealed=b; return y; } sealed=a; return x; }
static bool selfMirror(State s){ for(int c=0;c<7;c++) if(s.f[c]==SEALED) s.f[c]=OPEN; return keyOf(s)==keyOf(mirrored(s)); }
static unsigned rev(unsigned m){ unsigned r=0; for(int c=0;c<7;c++) if(m>>c&1) r|=1u<<(6-c); return r; }
typedef unordered_map<Key,vector<uint8_t>,KH> Table;
static void enter(Table&t,const State&s){ unsigned m; Key k=loose(s,m); auto&v=t[k]; for(uint8_t x:v) if(x==m) return; v.push_back(m); }
static bool has(const Table&t,const State&s){ unsigned m; Key k=loose(s,m); auto it=t.find(k); if(it==t.end()) return false; const bool sym=selfMirror(s); for(uint8_t x:it->second) if((m&~x)==0||(sym&&(rev(m)&~x)==0)) return true; return false; }
static string show(const State&s){ string z="@"; for(int c=0;c<7;c++){ if(c) z+=','; for(int r=0;r<s.h[c];r++) z+=(s.X&cell(c,r))?'x':(s.B&cell(c,r))?'b':'w'; if(s.f[c]==FLIPPED) z+='~'; else if(s.f[c]==CLOSED) z+='C'; else if(s.f[c]==SEALED) z+='*'; } return z; }
static bool read(const string&z,State&s){ memset(&s,0,sizeof s); int c=0; if(z.empty()||z[0]!='@') return false; for(size_t i=1;i<z.size();i++){ char ch=z[i]; if(ch==','){ if(++c>6) return false; continue; } if(ch=='b'||ch=='w'||ch=='x'){ if(s.h[c]>=T) return false; (ch=='b'?s.B:ch=='w'?s.W:s.X)|=cell(c,s.h[c]); if(ch=='x') s.mix[c]=true; s.h[c]++; } else if(ch=='~') s.f[c]=FLIPPED; else if(ch=='C') s.f[c]=CLOSED; else if(ch=='*') s.f[c]=SEALED; else return false; } return c==6; }
int main(int ac,char**av){ int kind=0; if(ac<2){puts("check12 file.c4e LIST ..");return 2;} FILE*f=fopen(av[1],"rb"); if(!f){puts("no file");return 2;} fseek(f,0,SEEK_END); D.resize(ftell(f)); rewind(f); if(fread(D.data(),1,D.size(),f)!=D.size()) return 2; fclose(f);
  if(rd()!='C'||rd()!='4'||rd()!='E'||((kind=rd())!='B'&&kind!='D')) fail("header"); int cap[7]; for(int c=0;c<7;c++) cap[c]=rd(); int hx=0,n0=0,so=0; if(kind=='B'){ hx=rd(); n0=rd(); so=rd(); } int fi=rd(); R=rd(); CAP=cap[0]; LOW=CAP+2; for(int c=0;c<7;c++) if(cap[c]!=CAP) fail("caps"); if(hx||n0||so||fi!=CAP) fail("mode"); if(CAP%2||CAP>14||R%2||R<2||R+4>=CAP) fail("block");
  for(int c=0;c<7;c++) for(int r=0;r<T;r++) for(int k=0;k<4;k++){ int dc=k?1:0,dr=k==0?1:k==1?0:k==2?1:-1,ec=c+3*dc,er=r+3*dr; if(ec>6||er<0||er>=T) continue; Line l; l.s=0; l.vert=k==0; l.low=max(r,er)<R+4; for(int i=0;i<4;i++) l.s|=cell(c+i*dc,r+i*dr); LINES.push_back(l); }
  int n=0,wm=255,b=255; string h; seen.reserve(1<<22); if(kind=='B'){ State s; memset(&s,0,sizeof s); n=rd(); for(int i=0;i<n;i++){ int c=rd(); if(c>6) fail("history"); h+=char('0'+c); drop(s,c,i%2); if(realFour(s.B)||realFour(s.W)) fail("game over in history"); }
  for(int c=0;c<7;c++) for(int r=R;r<min(s.h[c],R+4);r++) if(((s.B&cell(c,r))!=0)!=((r-R)%2==((s.B&cell(c,R))?0:1))) fail("history does not follow the pattern of the block");
  int tr0=rd(); wm=rd(); b=rd(); if(tr0) fail("tower"); if(b!=255&&wm!=255) fail("both b and wm set"); if(b==255){ if(n%2==0) fail("White must be to move"); } else { if(n%2) fail("Black must be to move"); if(b>6||(s.h[b]>=R&&s.h[b]<=R+4)||s.h[b]>=CAP) fail("first move"); drop(s,b,0); }
  if(wm!=255&&wm>20) fail("White action"); ONLY=wm; visit(s,0); if(wm!=255&&nReply==0) fail("nothing claimed"); }
  int nRoot=kind=='B'; while(rd()){ nRoot++; State x; memset(&x,0,sizeof x); for(int c=0;c<7;c++){ int hh=rd(),lo=rd(),hi=rd(),f=rd(),mi=rd(),m=lo|hi<<8; if(hh>CAP+1||f>3||mi>1) fail("extra position"); x.h[c]=hh; x.f[c]=f; x.mix[c]=mi; for(int r=0;r<hh;r++){ if(mi&&r>=R&&r<R+4) x.X|=cell(c,r); else if(m>>r&1) x.B|=cell(c,r); else x.W|=cell(c,r); } if(mi&&hh<=R) fail("extra position"); if(hh>R+1) for(int r=R;r<min(hh,R+4);r++) if(!mi&&((x.B&cell(c,r))!=0)!=((r-R)%2==((x.B&cell(c,R))?0:1))) fail("extra position does not follow the pattern of the block"); } if(realFour(x.B)||realFour(x.W)) fail("extra position is over"); visit(x,0); }
  if(pos!=D.size()) fail("extra bytes");
  if(getenv("DUMPSM")){ FILE*g=fopen(getenv("DUMPSM"),"w"); for(auto&x:all) fprintf(g,"%s\n",show(x).c_str()); fclose(g); }
  if(getenv("OUT")){ FILE*g=fopen(getenv("OUT"),"w"); for(auto&x:all) if(x.h[3]==R+7&&(x.f[3]==OPEN||x.f[3]==SEALED)) fprintf(g,"%s\n",show(x).c_str()); fclose(g); }
  Table own_,one; for(auto&x:all) enter(own_,x); uint64_t nl=0; for(int i=2;i<ac;i++){ FILE*g=fopen(av[i],"r"); if(!g) fail("list file"); static char buf[4096]; while(fscanf(g,"%4095s",buf)==1){ State x; if(!read(buf,x)) fail("list entry"); if(x.h[3]!=R+7||x.f[3]==FLIPPED||x.f[3]==CLOSED) continue; x.f[3]=OPEN; enter(one,x); nl++; } fclose(g); }
  uint64_t missA=0,missB=0; Table done; vector<string> A,B; for(auto&x:owed){ if(has(done,x)) continue; enter(done,x); if(!has(own_,x)){ missA++; A.push_back(show(x)); } if(!has(one,x)){ missB++; B.push_back(show(x)); } }
  if(getenv("OWED")){ FILE*g=fopen(getenv("OWED"),"w"); for(auto&x:A) fprintf(g,"A %s\n",x.c_str()); for(auto&x:B) fprintf(g,"B %s\n",x.c_str()); fclose(g); }
  if(missA||missB){ printf("INCOMPLETE %s after White plays %d: states %llu, centre pairs %llu, positions owed %llu, not proved here (a) %llu, not in the lists (b) %llu\n",h.c_str(),wm,(unsigned long long)seen.size(),(unsigned long long)nPair,(unsigned long long)done.size(),(unsigned long long)missA,(unsigned long long)missB); return 1; }
  if(kind=='D'){ printf("VERIFIED list of %d positions: Black wins each of them, White to move, for every even H >= %d, and with the block %d..%d 2k rows longer (k = 1, 2, ..) for every even H >= %d+2k | states %llu (nodes %llu, leaves %llu = %llu plans + %llu double threats), replies %llu, centre pairs %llu (%llu positions, all proved here and in the lists of %llu), depth %d\n",nRoot,LOW,R,R+3,LOW,(unsigned long long)seen.size(),(unsigned long long)nNode,(unsigned long long)nLeaf,(unsigned long long)nStatic,(unsigned long long)nDouble,(unsigned long long)nReply,(unsigned long long)nPair,(unsigned long long)done.size(),(unsigned long long)nl,maxDepth); return 0; }
  printf("VERIFIED %s%s%s : Black wins for every even H >= %d, and with the block %d..%d 2k rows longer (k = 1, 2, ..) for every even H >= %d+2k | states %llu (nodes %llu, leaves %llu = %llu plans + %llu double threats), replies %llu (%llu tempo, %llu late entries), immediate wins %llu, steps out of the block %llu, centre pairs %llu (%llu positions, all proved here and in the lists of %llu), claims %d, depth %d\n",h.c_str(),b==255?(wm==255?"":" after White plays "):" -> B",b==255?(wm==255?"":to_string(wm%7).c_str()):to_string(b).c_str(),LOW,R,R+3,LOW,(unsigned long long)seen.size(),(unsigned long long)nNode,(unsigned long long)nLeaf,(unsigned long long)nStatic,(unsigned long long)nDouble,(unsigned long long)nReply,(unsigned long long)nTempo,(unsigned long long)nEnter,(unsigned long long)nImm,(unsigned long long)nJump,(unsigned long long)nPair,(unsigned long long)done.size(),(unsigned long long)nl,nRoot,maxDepth); return 0; }
