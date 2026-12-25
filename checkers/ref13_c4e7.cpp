// made by mkref12.py
#include <cstdio>
#include <cstdlib>
#include <cstring>
#include <cstdint>
#include <vector>
#include <string>
#include <algorithm>
#include <unordered_set>
#include <unordered_map>
#include <random>
#include <functional>
using namespace std;
typedef unsigned __int128 Set;

struct RB{ int H; char g[7][48]; int h[7]; int n=0; void init(int H_){ H=H_; memset(g,0,sizeof g); memset(h,0,sizeof h); n=0; }
  bool four(int c,int r)const{ char v=g[c][r]; static const int dx[4]={1,0,1,1},dy[4]={0,1,1,-1}; for(int k=0;k<4;k++){ int q=1; for(int s=-1;s<=1;s+=2) for(int i=1;i<4;i++){ int x=c+s*i*dx[k],y=r+s*i*dy[k]; if(x<0||x>6||y<0||y>=H||g[x][y]!=v) break; q++; } if(q>=4) return true; } return false; }
  bool put(int c,int who){ if(h[c]>=H) return false; g[c][h[c]++]=who?2:1; n++; return true; }
  bool would(int c,int who){ if(h[c]>=H) return false; int r=h[c]; g[c][r]=who?2:1; bool z=four(c,r); g[c][r]=0; return z; }
  int winning(int who){ for(int c=0;c<7;c++) if(would(c,who)) return c; return -1; }
  int lines(int c){ int r=h[c],n=0; static const int dx[4]={1,0,1,1},dy[4]={0,1,1,-1}; for(int k=0;k<4;k++) for(int o=-3;o<=0;o++){ int w=0; bool ok=true; for(int i=0;i<4&&ok;i++){ int x=c+(o+i)*dx[k],y=r+(o+i)*dy[k]; if(x<0||x>6||y<0||y>=H||g[x][y]==1) ok=false; else if(g[x][y]==2) w++; } if(ok) n+=1+w*w*2; } return n; } };
static int whiteMove(RB&g,int style,mt19937_64&rng,int fav){ int w=g.winning(1); if(w>=0) return w; vector<int> safe,all; for(int c=0;c<7;c++) if(g.h[c]<g.H){ all.push_back(c); g.put(c,1); g.n--; bool lose=g.winning(0)>=0; g.h[c]--; g.g[c][g.h[c]]=0; if(!lose) safe.push_back(c); } if(all.empty()) return -1; vector<int>&v=safe.empty()?all:safe;
  if(style==0) return v[rng()%v.size()]; if(style==3){ if(rng()%8) for(int c:v) if(c==fav) return c; return v[rng()%v.size()]; } int best=-1; double bs=-1; for(int c:v){ double q=(rng()%1000)/1000.0; double z=style==1?g.lines(c)+q*6:g.lines(c)+q*25; if(z>bs){bs=z;best=c;} } return best; }
namespace E11{
// Stand-alone checker for C4EF certificates (exactly eleven centre stones, "Black wins from this position on 7 x H for every even H >= 14").
//   check13 cert.c4e A=LIST .. B=LIST ..     A: positions with 13 centre stones that check12 has proved for every even H >= 16 (its option OUT=file), B: positions with one free centre cell proved by check7 / check8
//
// It is check5 (every column exact up to 12 rows, above that everything only answered) with one more answer.  Centre pair: White puts the twelfth stone on the centre and Black the thirteenth.  The board position then
// has 13 centre stones; inBlockModel() writes it down in the notation of check12 (real rows 1-6 as they are, real rows 7-10 as the block of four rows, real rows 11-14 as they are).  The file marks such an answer with
// the reply code 250, and at the end the program demands that every such position stands in a list A (used for H >= 16) and in a list B (used for H = 14, where exactly one free centre cell is left).
// It shares no code with the search engine.  Everything is decided from an explicit list of lines of four.
//
// Position = exact stones up to a cap + one flag per column.  Columns are bottom-up, row 0 first; Black (first player) needs four.
//   open    : the column is known exactly and both sides may play in it
//   sealed  : (by choice, or because it reached its cap) Black answers every White stone here in the same column, so above the known part
//             White can only own rows h, h+2, ...;  if h is odd one cell is left over at the very top: White may take it ("close") or Black may
//             use the column for one free move ("flip"), after which White may own any row >= h
//   centre  : if N0 > 0 the centre column is, from height N0 (odd) on, known only through r = number of cells left to the top: r = 1, 2, 3 or
//             "odd and at least 3"; White may own the odd rows there, and the even ones too once he has moved on an even row (we = 1)
// White never owns two consecutive cells above the known part of a column, so a vertical line needs three real White stones below the next cell.
//
// Shift rule.  Call a White cell "covered" when the cell directly below it is certainly Black's at the moment White owns it: a real White stone (or
// White's next stone) on top of a Black stone, and every cell above the next free one of an answered column (Black owns every other cell there).
// White can never complete a slanted or horizontal line of four covered cells: the four cells directly below form a line too, they were filled
// earlier and they are all Black's, so the game was over before.  Hence only lines with at least one uncovered cell have to be excluded.
static const int ROWS=17; static int cap_[7],HX=0,N0=0,SOFT=0,LOW=0,FILL=0,BOARD=ROWS;
static inline Set cell(int c,int r){return (Set)1<<(c*17+r);}
struct Line{Set s; bool vert;}; static vector<Line> LINES;
static vector<uint8_t> D; static size_t pos=0;
static void fail(const char*m){ printf("REJECTED at byte %zu: %s\n",pos,m); exit(1); }
static uint8_t rd(){ if(pos>=D.size()) fail("stream ends early"); return D[pos++]; }
enum{OPEN=0,CLOSED=1,FLIPPED=2,SEALED=3};
struct State{ Set B,W; int h[7],f[7],r,we; };   // r: 0 centre not tracked, 1,2,3, 4 = odd and >= 3, 5 = centre finished
struct Key{uint64_t a,b,c,d; bool operator==(const Key&o)const{return a==o.a&&b==o.b&&c==o.c&&d==o.d;}};
struct KH{size_t operator()(const Key&k)const{uint64_t x=k.a*0x9E3779B97F4A7C15ull^(k.b+0x7F4A7C15)*0xC2B2AE3D27D4EB4Full^k.c*0x165667B19E3779F9ull^(k.d+77)*0xD6E8FEB86659FD93ull; x^=x>>29; x*=0xBF58476D1CE4E5B9ull; return x^(x>>32);}};
static unordered_set<Key,KH> seen; static uint64_t nLeaf=0,nNode=0,nStatic=0,nDouble=0,nReply=0,nImm=0,nTempo=0; static int maxH=0,maxDepth=0;
static bool tracked(const State&s,int c){return c==3&&s.r>0;}
static bool realFour(Set x){ for(auto&l:LINES) if((x&l.s)==l.s) return true; return false; }
static bool can(Set P,Set V,Set C){ for(auto&l:LINES){ Set t=l.vert?V:P; if((t&l.s)==l.s&&(l.vert||(C&l.s)!=l.s)) return true; } return false; }     // P: cells for slanted/horizontal lines, V: cells for vertical lines
static bool flat(Set P,Set C){ for(auto&l:LINES) if(!l.vert&&(P&l.s)==l.s&&(C&l.s)!=l.s) return true; return false; }
static bool live(const State&s,int c){ if(tracked(s,c)&&s.r==5) return false; return s.f[c]==OPEN||s.f[c]==SEALED; }
static bool oddCol(const State&s,int c){ if(tracked(s,c)) return s.r==1||s.r==3||s.r==4; return s.h[c]%2==1; }
static bool sealedCol(const State&s,int c){ return s.f[c]!=OPEN||s.h[c]>=cap_[c]; }
static Set above(const State&s,int c,int step){ Set p=0; for(int r=s.h[c];r<BOARD;r+=step) p|=cell(c,r); return p; }
static Set blackCells(const State&s){ Set occ=s.B|s.W,z=0; for(auto&l:LINES){ if(l.s&s.W) continue; Set m=l.s&~s.B; if(m&&(m&(m-1))==0) z|=m; } z&=~occ; for(int c=0;c<7;c++) for(int r=0;r<ROWS;r++) if(r>=LOW||(tracked(s,c)&&r>=N0)) z&=~cell(c,r); return z; }
static int poison(const State&s,Set bc,int c){ if(!live(s,c)||tracked(s,c)) return 99; for(int y=s.h[c]+1;y<ROWS;y+=2) if(bc&cell(c,y)) return y; return 99; }
// rows White may own above the known part of column c under Black's answering strategy. final: judged as part of a finished plan
static Set own(const State&s,Set bc,int c,bool final){ if(s.f[c]==FLIPPED) return HX?above(s,c,1)&~cell(c,HX-1):above(s,c,1); /* known height: after Black's free move the top cell is Black's */ if(FILL&&s.f[c]==CLOSED&&!tracked(s,c)){ Set q=0; for(int r=FILL+1;r<BOARD;r+=2) q|=cell(c,r); return q; } if(tracked(s,c)) return (s.we||(final&&s.r==2))?above(s,c,1):above(s,c,2); Set p=0; int lim=poison(s,bc,c); for(int r=s.h[c];r<BOARD&&r<lim;r+=2) p|=cell(c,r); if(HX&&live(s,c)&&oddCol(s,c)) p&=~cell(c,HX-1); /* known height: the last cell of an odd column is White's only if he uses the column up, see tempo() */ return p; }
static Set nextCells(const State&s,int c){ if(tracked(s,c)) return cell(3,N0)|cell(3,N0+1)|cell(3,N0+2); return s.h[c]<ROWS?cell(c,s.h[c]):0; }
static Set coveredCells(const State&s){ Set k=0; for(int c=0;c<7;c++) for(int r=0;r<ROWS;r++){ bool y; if(tracked(s,c)&&r>=N0&&(s.we||s.r==2)) y=false; /* White may move twice in a row in the centre */ else if(r<=s.h[c]) y=r>0&&(s.B&cell(c,r-1)); else y=true; if(y) k|=cell(c,r); } return k; }
static bool tempo(unsigned both,unsigned bo,Set P0,Set V0,const Set*U,Set C,const State&s){ for(int w=0;w<7;w++) if(both>>w&1){ unsigned rest=both&~(1u<<w); bool ok=false; Set P=P0,V=V0; if(HX&&!tracked(s,w)&&oddCol(s,w)){ P|=cell(w,HX-1); if(s.h[w]==HX-1) V|=cell(w,HX-1); } /* White has taken the last cell of column w */ if(can(P,V,C)) return false; for(int f=0;f<7&&!ok;f++) if((rest|bo)>>f&1){ Set Q=P|U[f]; if(!flat(Q,C)&&tempo(rest&~(1u<<f),bo&~(1u<<f),Q,V,U,C,s)) ok=true; } if(!ok) return false; } return true; }
static bool plan(const State&s,Set bc){ // Black now answers in the same column everywhere and waits for White to run out of moves
  Set ow[7],U[7]; unsigned odd=0,frz=0; for(int c=0;c<7;c++){ ow[c]=own(s,bc,c,true); U[c]=above(s,c,1); if(HX) U[c]&=~cell(c,HX-1); if(tracked(s,c)&&s.r==1) U[c]=0; if(live(s,c)&&oddCol(s,c)){ odd|=1u<<c; if(poison(s,bc,c)<99) frz|=1u<<c; } }
  Set P=s.W,V=s.W,C=coveredCells(s); for(int c=0;c<7;c++){ P|=ow[c]; V|=ow[c]&nextCells(s,c); }
  if(frz&&!can(P,V,C)) for(int m=0;m<7;m++) if(frz>>m&1) if(tempo(odd&~frz,frz&~(1u<<m),P,V,U,C,s)) return true;
  for(int m=0;m<7;m++) if(s.f[m]==OPEN&&s.h[m]<cap_[m]&&s.h[m]%2==0){ int h=s.h[m],y=-1; for(int r=h+2;r<ROWS;r+=2) if(bc&cell(m,r)){y=r;break;} if(y<0||poison(s,bc,m)<y) continue; Set Q=s.W,VV=s.W,mine=cell(m,y-1),Um=0; for(int r=h;r<=y-2;r+=2) mine|=cell(m,r); for(int r=h;r<y;r++) Um|=cell(m,r); for(int c=0;c<7;c++) if(c!=m){ Q|=ow[c]; VV|=ow[c]&nextCells(s,c); } Q|=mine; VV|=mine&(cell(m,h)|cell(m,h+1)); Set C2=C&~cell(m,y-1); /* row y-1 may lie on a White stone */ if(can(Q,VV,C2)) continue; Set U2[7]; memcpy(U2,U,sizeof U); U2[m]=Um; if(tempo((odd&~frz)|(1u<<m),frz,Q,VV,U2,C2,s)) return true; }
  return false; }
static Key keyOf(const State&s){ Key k; k.a=k.b=k.c=0; for(int i=0;i<7;i++){ uint64_t v=(uint64_t)((s.B>>(17*i))&0x1FFFF); if(i<3) k.a=k.a<<17|v; else if(i<6) k.b=k.b<<17|v; else k.c=v; } k.d=s.r*2+s.we; for(int i=0;i<7;i++) k.d=k.d<<7|(uint64_t)(s.h[i]*4+s.f[i]); return k; }
static State mirrored(const State&s){ State t=s; t.B=t.W=0; for(int c=0;c<7;c++){ t.B|=((s.B>>(17*c))&0x1FFFF)<<(17*(6-c)); t.W|=((s.W>>(17*c))&0x1FFFF)<<(17*(6-c)); t.h[6-c]=s.h[c]; t.f[6-c]=s.f[c]; } return t; }
static bool less_(const Key&x,const Key&y){ return x.a!=y.a?x.a<y.a:x.b!=y.b?x.b<y.b:x.c!=y.c?x.c<y.c:x.d<y.d; }
static void drop(State&s,int c,int who){ (who?s.W:s.B)|=cell(c,s.h[c]); s.h[c]++; if(c==3&&N0&&s.h[3]==N0) s.r=4; }
static vector<string> owed; static uint64_t nPair=0;
// the position after the centre pair in the notation of check12; false if a column does not follow the pattern of the block (Black only answers there) or a White stone in the block is not answered yet
static bool inBlockModel(const State&s,string&z){ if(s.f[3]!=OPEN||s.h[3]!=11) return false; z="@"; for(int c=0;c<7;c++){ if(c) z+=','; if(c==3){ z+="bwbwbwbwbwbwb"; continue; } string v; for(int r=0;r<s.h[c];r++) v+=(s.B&cell(c,r))?'b':'w'; const int h=s.h[c]; string low=v.substr(0,min(h,6)),up=h>6?v.substr(6):""; auto starts=[&](const char*p){ return up.compare(0,strlen(p),p)==0; };
    if(s.f[c]==CLOSED){ if(!starts("wbwb")&&!starts("bwbw")) return false; if(h<13) up+='b'; up+='w'; z+=low+up+"C"; continue; }   // the column is used up: above row 12 Black and White follow each other to the top
    string flag=s.f[c]==FLIPPED?"~":s.f[c]==SEALED?"*":"";
    if(up=="") ; else if(up=="b"||up=="bwb"||up=="bwbwb") up="b"; else if(up=="wb"||up=="wbwb") up=""; else if(up=="wbb"||up=="wbbwb") up="x";
    else if(h==11&&starts("wbwb")) ; else if(h>=12&&(starts("wbwb")||starts("bwbwbw"))){ if(flag=="") flag="*"; } else if(h>=12&&starts("wbbwbw")){ up="xxxx"+up.substr(4); if(flag=="") flag="*"; } else return false;   // from 12 rows on further pairs may lie above: only answered
    z+=low+up+flag; } return true; }
struct Rec{ bool leaf; uint8_t r[21],m[21]; }; static unordered_map<Key,Rec,KH> REC;
static int ONLY=255; // first position: only this White action is claimed
static int TOWER=0;  // 1: exactly one cell is left in the centre, 4: any odd number >= 3
static void visit(const State&s,int depth){ int only=ONLY; ONLY=255;
  if(only==255&&!seen.insert(min(keyOf(s),keyOf(mirrored(s)),less_)).second) return; if(depth>maxDepth) maxDepth=depth;
  for(int c=0;c<7;c++){ if(s.h[c]>maxH) maxH=s.h[c]; bool filled=FILL&&!tracked(s,c)&&s.f[c]==CLOSED; if(filled){ if(s.h[c]!=FILL&&s.h[c]!=FILL+1) fail("finished column with a wrong height"); continue; } /* FILL+1: Black's last answer stood on row FILL */ if(!tracked(s,c)&&s.h[c]>cap_[c]+((HX||SOFT)?0:1)) fail("column too high"); if(!tracked(s,c)&&(s.f[c]==CLOSED||s.f[c]==FLIPPED)&&s.h[c]%2==0) fail("tempo flag on an even column"); }
  Set bc=blackCells(s),WP=s.W,WV=s.W,CV=coveredCells(s); for(int c=0;c<7;c++) if(sealedCol(s,c)){ Set o=own(s,bc,c,false); WP|=o; WV|=o&nextCells(s,c); }
  if(realFour(s.B)) fail("black already has four"); if(can(WP,WV,CV)) fail("white may complete a line in sealed columns");
  if(s.r==2&&!s.we){ Set e=above(s,3,1); if(can(WP|e,WV|(e&nextCells(s,3)),CV)) fail("white may win on the even row of the centre"); }
  int thr=0; for(int c=0;c<7;c++) if(!sealedCol(s,c)){ Set x=cell(c,s.h[c]); if(can(WP|x,WV|x,CV)) fail("white wins at once"); if(bc&x) thr++; }
  if(HX) for(int c=0;c<7;c++) if(!tracked(s,c)&&sealedCol(s,c)&&live(s,c)&&oddCol(s,c)&&s.h[c]<HX&&poison(s,bc,c)==99&&can(WP|cell(c,HX-1),WV|(s.h[c]==HX-1?cell(c,HX-1):0),CV)) fail("white wins with the last cell of an odd column");
  uint8_t tag=only==255?rd():'N'; Rec rec; memset(&rec,0xEE,sizeof rec); rec.leaf=tag=='L'; if(rec.leaf&&only==255) REC[keyOf(s)]=rec;
  if(tag=='L'){ nLeaf++; if(thr>=2){nDouble++;return;} if(!plan(s,bc)) fail("leaf not justified"); nStatic++; return; }
  if(tag!='N') fail("bad tag"); nNode++; State ms=mirrored(s); bool sym=keyOf(s)==keyOf(ms); int acts=0; vector<State> next;
  for(int a=0;a<14;a++){ int c=a%7; State t=s; int fresh=-1; bool legal;
    if(a<7) legal=!sealedCol(s,c); else if(tracked(s,c)) legal=s.f[3]!=CLOSED&&s.f[3]!=FLIPPED&&s.r>=1&&s.r<=4; else legal=sealedCol(s,c)&&live(s,c)&&s.h[c]%2==1&&poison(s,bc,c)==99&&!(HX&&s.h[c]>=HX);
    if(!legal) continue; acts++; if(only!=255){ if(a!=(only==10?10:only)) continue; } else if(sym&&c>3) continue;
    if(a<7){ drop(t,c,1); if(!HX&&!SOFT&&t.h[c]==cap_[c]&&!tracked(t,c)) fresh=c; }
    else if(tracked(s,c)){ if(s.r==1){t.r=5;t.f[3]=CLOSED;} else if(s.r==2){t.r=1;t.we=1;} else t.r=2; }
    else { t.f[c]=CLOSED; if(FILL) for(int r=s.h[c];r<FILL;r++) drop(t,c,(r-s.h[c])%2?0:1); } // White used the column up; Black answered every other time
    bool open[7]; Set b2=blackCells(t); bool imm=false; for(int d=0;d<7;d++){ open[d]=t.f[d]==OPEN&&!(tracked(t,d))&&(t.h[d]<cap_[d]||d==fresh); if(open[d]&&(b2&cell(d,t.h[d]))) imm=true; }
    if(imm){nImm++;rec.r[a]=0xFF;continue;}
    int r=rd(),m=rd(); nReply++; rec.r[a]=r; rec.m[a]=m;
    if(r==250){ string z; if(a!=3||m!=0||!inBlockModel(s,z)) fail("centre pair does not fit"); owed.push_back(z); nPair++; continue; }
    if(r<7){ if(!open[r]) fail("reply in a column that is not open"); drop(t,r,0); }
    else if(r==10&&tracked(t,3)){ if(t.f[3]==CLOSED||t.f[3]==FLIPPED||t.r<1||t.r>4) fail("centre is finished"); if(TOWER==4&&t.r==2&&a!=10) fail("late answer in the centre"); /* r=2 means "an even number of cells" here. Answered at once, White's centre stone changes nothing but the number of cells: the position is the one before it with two cells fewer, which is this claim again (induction on the number of cells) or, with one cell left, the state r=1 that is checked next. A later answer would not lead back to a position that has been checked for every number of cells. */ if(t.r==1){t.r=5;t.f[3]=CLOSED;} else if(t.r==2) t.r=1; else if(t.r==3) t.r=2; else {t.r=5;t.f[3]=FLIPPED;} nTempo++; }
    else if(r<14){ int d=r-7; if(open[d]||!live(t,d)||t.h[d]%2==0||!sealedCol(t,d)||(HX&&t.h[d]>=HX)) fail("illegal tempo move"); t.f[d]=FLIPPED; nTempo++; }
    else fail("bad reply code");
    for(int d=0;d<7;d++) if(m>>d&1){ if(t.f[d]!=OPEN) fail("sealing a column twice"); t.f[d]=SEALED; }
    next.push_back(t); }
  if(!acts) fail("white is never forced to lose here"); if(only==255) REC[keyOf(s)]=rec; else { auto it=REC.find(keyOf(s)); if(it==REC.end()) REC[keyOf(s)]=rec; else { it->second.leaf=false; it->second.r[only]=rec.r[only]; it->second.m[only]=rec.m[only]; } }
  for(const State&t:next) visit(t,depth+1); }
// lists: a claim with more sealed columns (Black only answers there) covers the same position with fewer; mirror images count as equal
typedef unordered_map<string,vector<uint8_t>> Table;
static bool split(const string&z,string col[7],unsigned&seal){ if(z.empty()||z[0]!='@') return false; int c=0; seal=0; for(int i=0;i<7;i++) col[i].clear(); for(size_t i=1;i<z.size();i++){ if(z[i]==','){ if(++c>6) return false; } else if(z[i]=='*') seal|=1u<<c; else col[c]+=z[i]; } return c==6; }
static string norm(const string col[7],unsigned&seal){ string a,b; unsigned r=0; for(int c=0;c<7;c++){ a+=col[c]+","; b+=col[6-c]+","; if(seal>>c&1) r|=1u<<(6-c); } if(b<a){ seal=r; return b; } return a; }
static void readList(const char*fn,Table&t,uint64_t&n){ FILE*g=fopen(fn,"r"); if(!g) fail("list file"); static char buf[4096]; while(fscanf(g,"%4095s",buf)==1){ string col[7]; unsigned se; if(!split(buf,col,se)) fail("list entry"); se&=~8u; if(col[3]!="bwbwbwbwbwbwb") continue; string k=norm(col,se); auto&v=t[k]; bool old=false; for(uint8_t x:v) if(x==se) old=true; if(!old) v.push_back(se); n++; } fclose(g); }
static bool has(const Table&t,const string&z){ string col[7]; unsigned se; if(!split(z,col,se)) return false; string k=norm(col,se); auto it=t.find(k); if(it==t.end()) return false; unsigned r=0; bool sym=true; for(int c=0;c<7;c++){ if(col[c]!=col[6-c]) sym=false; if(se>>c&1) r|=1u<<(6-c); } for(uint8_t x:it->second) if((se&~x)==0||(sym&&(r&~x)==0)) return true; return false; }
struct Plan{ int opt,m,y; unsigned both,bo; Set P,V,U[7],C; };
static bool planOf(const State&s,Set bc,Plan&p){ // Black now answers in the same column everywhere and waits for White to run out of moves
  Set ow[7],U[7]; unsigned odd=0,frz=0; for(int c=0;c<7;c++){ ow[c]=own(s,bc,c,true); U[c]=above(s,c,1); if(HX) U[c]&=~cell(c,HX-1); if(tracked(s,c)&&s.r==1) U[c]=0; if(live(s,c)&&oddCol(s,c)){ odd|=1u<<c; if(poison(s,bc,c)<99) frz|=1u<<c; } }
  Set P=s.W,V=s.W,C=coveredCells(s); for(int c=0;c<7;c++){ P|=ow[c]; V|=ow[c]&nextCells(s,c); }
  if(frz&&!can(P,V,C)) for(int m=0;m<7;m++) if(frz>>m&1) if(tempo(odd&~frz,frz&~(1u<<m),P,V,U,C,s)){ p.V=V; p.opt=1;p.m=m;p.y=poison(s,bc,m);p.both=odd&~frz;p.bo=frz&~(1u<<m);p.P=P;p.C=C;memcpy(p.U,U,sizeof U); return true; }
  for(int m=0;m<7;m++) if(s.f[m]==OPEN&&s.h[m]<cap_[m]&&s.h[m]%2==0){ int h=s.h[m],y=-1; for(int r=h+2;r<ROWS;r+=2) if(bc&cell(m,r)){y=r;break;} if(y<0||poison(s,bc,m)<y) continue; Set Q=s.W,VV=s.W,mine=cell(m,y-1),Um=0; for(int r=h;r<=y-2;r+=2) mine|=cell(m,r); for(int r=h;r<y;r++) Um|=cell(m,r); for(int c=0;c<7;c++) if(c!=m){ Q|=ow[c]; VV|=ow[c]&nextCells(s,c); } Q|=mine; VV|=mine&(cell(m,h)|cell(m,h+1)); Set C2=C&~cell(m,y-1); /* row y-1 may lie on a White stone */ if(can(Q,VV,C2)) continue; Set U2[7]; memcpy(U2,U,sizeof U); U2[m]=Um; if(tempo((odd&~frz)|(1u<<m),frz,Q,VV,U2,C2,s)){ p.V=VV; p.opt=2;p.m=m;p.y=y;p.both=(odd&~frz)|(1u<<m);p.bo=frz;p.P=Q;p.C=C2;memcpy(p.U,U2,sizeof U2); return true; } }
  return false; }
struct Side{ State q; bool inPlan; Plan p; }; static int WM0=255; static State S0; static string HAND; static long nPlan=0,nPairs=0,nFlip=0;
static int step(RB&g,Side&x,int c,const char*&err){ State&q=x.q; Plan&p=x.p; HAND.clear(); int H=g.H,row=g.h[c]; g.put(c,1); if(g.four(c,row)){ err="WHITE WINS"; return -1; } if(g.n==7*H){ err="draw"; return -1; } int b=g.winning(0); if(b>=0){ g.put(b,0); return 1; }
  int reply=-1; auto follow=[&](){ if(g.h[c]>=H) err="cannot answer above"; else reply=c; };
  if(!x.inPlan){ auto itr=REC.find(keyOf(q)); bool mir=false; if(itr==REC.end()){ itr=REC.find(keyOf(mirrored(q))); mir=true; } if(itr==REC.end()){ err="state unknown"; return -1; }
    if(itr->second.leaf){ if(!planOf(q,blackCells(q),p)){ err="double threat but no win, or no plan"; return -1; } x.inPlan=true; nPlan++; }
    else { int a=-1; if(!sealedCol(q,c)){ if(row!=q.h[c]){ err="height differs"; return -1; } a=c; } else if(row+1<H) follow(); else a=7+c; if(err) return -1;
      if(a>=0){ const Rec&rc=itr->second; bool sym=keyOf(q)==keyOf(mirrored(q)); int la=mir?(a/7)*7+6-a%7:a; if(sym&&la%7>3){ la=(la/7)*7+6-la%7; mir=!mir; } int r=rc.r[la],m=rc.m[la]; if(r==0xEE){ err="action not in the strategy"; return -1; } if(r==0xFF){ err="strategy expected an immediate win"; return -1; }
        if(r==250){ if(!inBlockModel(q,HAND)){ err="centre pair does not fit"; return -1; } if(row+1>=H){ err="no cell for the answer in the centre"; return -1; } g.put(3,0); nPairs++; return g.four(3,row+1)?1:0; }
        if(mir){ r=(r/7)*7+6-r%7; int m2=0; for(int d=0;d<7;d++) if(m>>d&1) m2|=1<<(6-d); m=m2; }
        if(a<7) drop(q,c,1); else { q.f[c]=CLOSED; int h0=q.h[c]; for(int z=h0;z<FILL;z++) drop(q,c,(z-h0)%2?0:1); }
        int d=r%7; if(r<7){ if(g.h[d]!=q.h[d]){ err="height differs"; return -1; } drop(q,d,0); } else { q.f[d]=FLIPPED; nFlip++; } for(int e=0;e<7;e++) if(m>>e&1) q.f[e]=SEALED; reply=d; } } }
  if(x.inPlan&&reply<0&&!err){ bool need=false; if(p.opt==2&&c==p.m&&(p.both>>c&1)){ if(row==p.y-2) need=true; else follow(); } else if(row+1<H) follow(); else need=true;
    if(need){ if(!(p.both>>c&1)){ err="plan: tempo from an unexpected column"; return -1; } unsigned rest=p.both&~(1u<<c); bool ok=false; for(int f=0;f<7&&!ok;f++) if((rest|p.bo)>>f&1){ Set Q=p.P|p.U[f]; if(!flat(Q,p.C)&&tempo(rest&~(1u<<f),p.bo&~(1u<<f),Q,p.V,p.U,p.C,q)){ p.both=rest&~(1u<<f); p.bo&=~(1u<<f); p.P=Q; reply=f; ok=true; } } if(!ok){ err="plan: no free move"; return -1; } } }
  if(err) return -1; if(reply<0){ err="no reply"; return -1; } int rr=g.h[reply]; if(!g.put(reply,0)){ err="reply column full"; return -1; } if(g.four(reply,rr)) return 1; if(g.n==7*H){ err="draw"; return -1; } return 0; }
static void load(const char*fn){ FILE*f=fopen(fn,"rb"); if(!f){puts("no file");exit(2);} fseek(f,0,SEEK_END); D.resize(ftell(f)); rewind(f); if(fread(D.data(),1,D.size(),f)!=D.size()) exit(2); fclose(f);
  if(rd()!='C'||rd()!='4'||rd()!='E') fail("header"); int ver=rd(); if(ver!='F') fail("header"); ver='3'; int mc=0; for(int c=0;c<7;c++) cap_[c]=rd(); HX=rd(); N0=rd(); SOFT=rd(); if(ver=='3') FILL=rd(); if(HX){ if(HX>ROWS) fail("height too large"); BOARD=HX; }
  for(int c=0;c<7;c++){ if(N0&&c==3){ if(cap_[3]!=N0||N0%2==0) fail("centre height"); continue; } if(cap_[c]%2) fail("caps must be even"); if(!HX&&cap_[c]>12) fail("cap too large"); /* an uncovered White cell lies at row <= cap (or in the tracked centre, where everything repeats every two rows), so 17 rows show every harmful line */ mc=max(mc,cap_[c]); }
  if(N0&&(N0>13||mc>10)) fail("cap or centre height too large"); /* tracked centre needs max_h+5 <= 16 < ROWS and N0+2 < ROWS */
  LOW=HX?HX:SOFT?SOFT:mc+2; if(SOFT&&(SOFT%2||mc>SOFT)) fail("caps above the lowest height"); if(FILL&&(FILL%2||FILL>LOW||FILL<mc)) fail("fill height"); if(!HX&&FILL>14) fail("fill height too large");
  for(int c=0;c<7;c++) for(int r=0;r<BOARD;r++) for(int k=0;k<4;k++){ int dc=k?1:0,dr=k==0?1:k==1?0:k==2?1:-1,ec=c+3*dc,er=r+3*dr; if(ec>6||er<0||er>=BOARD) continue; Line l; l.s=0; l.vert=k==0; for(int i=0;i<4;i++) l.s|=cell(c+i*dc,r+i*dr); LINES.push_back(l); }
  State s; memset(&s,0,sizeof s); int n=rd(); string h; for(int i=0;i<n;i++){ int c=rd(); if(c>6) fail("history"); h+=char('0'+c); drop(s,c,i%2); if(realFour(s.B)||realFour(s.W)) fail("game over in history"); } int tr0=rd(),wm=ver=='3'?rd():255,b=rd();
  if(b!=255&&wm!=255) fail("both b and wm set");
  if(N0&&s.h[3]>N0) fail("history too high in the centre"); if(tr0){ if(!N0||s.h[3]!=N0||tr0>4) fail("tower state"); s.r=tr0; TOWER=tr0; if(tr0!=1&&tr0!=4) fail("tower state"); } if(N0&&!tr0) fail("tower state"); int FROM=LOW; if(N0) FROM=max(LOW,N0+(tr0==1?1:3)); if(N0&&HX) fail("tower with known height"); /* the claim starts at height FROM; Black cells are still only used below row LOW */
  if(b==255){ if(n%2==0) fail("White must be to move"); } else { if(n%2) fail("Black must be to move"); if(b>6||s.h[b]>=cap_[b]) fail("first move"); drop(s,b,0); }
  seen.reserve(1<<22); if(wm!=255&&wm>13) fail("White action"); ONLY=wm; if(wm!=255) nReply=0; S0=s; WM0=wm; visit(s,0); if(wm!=255&&nReply==0) fail("nothing claimed"); if(pos!=D.size()) fail("extra bytes"); if(HX||N0||SOFT||FILL!=12) fail("mode"); for(int c=0;c<7;c++) if(cap_[c]!=12) fail("mode");
 }
}
namespace BC{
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
static unordered_set<Key,KH> seen; static vector<State> owed,all; static uint64_t nPairC=0; static uint64_t nLeaf=0,nNode=0,nStatic=0,nDouble=0,nReply=0,nImm=0,nTempo=0,nJump=0,nEnter=0; static int maxDepth=0;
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
static bool tempo(unsigned both,unsigned bo,Set P0,Set V0,const Set*U,Set C,const State&s){ for(int w=0;w<7;w++) if(both>>w&1){ unsigned rest=both&~(1u<<w); bool ok=false; Set P=P0,V=V0; if(can(P,V,C)) return false; for(int f=0;f<7&&!ok;f++) if((rest|bo)>>f&1){ Set Q=P|U[f]; if(!flat(Q,C)&&tempo(rest&~(1u<<f),bo&~(1u<<f),Q,V,U,C,s)) ok=true; } if(!ok) return false; } return true; }
static bool plan(const State&s,const Cells&k){ // Black now answers in the same column everywhere and waits for White to run out of moves
  const Set bc=k.all; Set ow[7],U[7]; unsigned odd=0,frz=0; for(int c=0;c<7;c++){ ow[c]=own(s,k,c,true); U[c]=above(s,c,1,T); if(live(s,c)&&oddCol(s,c)){ odd|=1u<<c; if(poison(s,bc,c)<99) frz|=1u<<c; } }
  Set P=s.W|s.X,V=s.W,C=coveredCells(s); for(int c=0;c<7;c++){ P|=ow[c]; V|=ow[c]&nextCell(s,c); }
  if(frz&&!can(P,V,C)) for(int m=0;m<7;m++) if(frz>>m&1) if(tempo(odd&~frz,frz&~(1u<<m),P,V,U,C,s)) return true;
  for(int m=0;m<7;m++) if(!answered(s,m)&&s.h[m]%2==0){ int h=s.h[m],y=-1; for(int r=h+2;r<T;r+=2) if((bc&cell(m,r))&&!(r>=R&&r<R+4)){y=r;break;} if(y<0||poison(s,bc,m)<y) continue; Set Q=s.W|s.X,VV=s.W,mine=cell(m,y-1),Um=0; for(int r=h;r<=y-2;r+=2) mine|=cell(m,r); for(int r=h;r<y;r++) Um|=cell(m,r); for(int c=0;c<7;c++) if(c!=m){ Q|=ow[c]; VV|=ow[c]&nextCell(s,c); } Q|=mine; VV|=mine&(cell(m,h)|cell(m,h+1)); Set C2=C&~cell(m,y-1); /* row y-1 may lie on a White stone */ if(can(Q,VV,C2)) continue; Set U2[7]; memcpy(U2,U,sizeof U); U2[m]=Um; if(tempo((odd&~frz)|(1u<<m),frz,Q,VV,U2,C2,s)) return true; }
  return false; }
static Key keyOf(const State&s){ Key k; k.a=k.b=k.c=0; const Set M=((Set)1<<W17)-1; for(int i=0;i<7;i++){ uint64_t v=(uint64_t)((s.B>>(W17*i))&M); if(i<3) k.a=k.a<<W17|v; else if(i<6) k.b=k.b<<W17|v; else k.c=v; } k.d=0; for(int i=0;i<7;i++) k.d=k.d<<8|(uint64_t)(s.h[i]*8+s.f[i]*2+s.mix[i]); return k; }
static State mirrored(const State&s){ const Set M=((Set)1<<W17)-1; State t=s; t.B=t.W=t.X=0; for(int c=0;c<7;c++){ t.X|=((s.X>>(W17*c))&M)<<(W17*(6-c)); t.mix[6-c]=s.mix[c]; t.B|=((s.B>>(W17*c))&M)<<(W17*(6-c)); t.W|=((s.W>>(W17*c))&M)<<(W17*(6-c)); t.h[6-c]=s.h[c]; t.f[6-c]=s.f[c]; } return t; }
static bool less_(const Key&x,const Key&y){ return x.a!=y.a?x.a<y.a:x.b!=y.b?x.b<y.b:x.c!=y.c?x.c<y.c:x.d<y.d; }
static void drop(State&s,int c,int who){ if(s.h[c]>=T) fail("column overflow"); (who?s.W:s.B)|=cell(c,s.h[c]); s.h[c]++; }
static void climb(State&t,int c,int last){ int h=t.h[c]; for(int r=h;r<=last;r++){ if(t.mix[c]&&r<R+4){ t.X|=cell(c,r); t.h[c]++; } else drop(t,c,(r-h)%2?0:1); } }   // White climbs up to row `last`, Black answers each stone
// The position after White's stone and Black's answer on top of the untouched centre, described with a block that is two rows longer; false if a column does not fit
static bool lowered(const State&s,State&t){ if(s.f[3]!=OPEN||s.h[3]!=R+7) return false; t=s; const int A=R+4; auto who=[&](int c,int r){ return r>=s.h[c]?0:(s.B&cell(c,r))?1:(s.W&cell(c,r))?2:3; };   // 0 empty, 1 Black, 2 White, 3 unknown
  for(int c=0;c<7;c++) if(c!=3){ const int h=s.h[c]; const bool onBlack=h>R&&((s.B|s.X)&cell(c,R)); if(s.f[c]!=CLOSED&&h<=R+1) continue; if(h<A+2) return false;
    if(who(c,A)!=(onBlack?1:2)||who(c,A+1)!=(onBlack?2:1)) return false;                         // the two rows must continue the pattern of the block
    for(int r=A;r<T;r++) t.B&=~cell(c,r),t.W&=~cell(c,r);
    if(s.f[c]==CLOSED){ t.h[c]=max(h-2,CAP); for(int r=A;r<t.h[c];r++){ int x=r+2<h?who(c,r+2):r%2?2:1; (x==1?t.B:t.W)|=cell(c,r); } continue; }   // closed: every cell is known, White owns the odd rows higher up
    if(onBlack&&who(c,A+2)!=1) return false;
    t.h[c]=h-2; if(h-2==A+(onBlack?1:0)){ t.h[c]=onBlack?R+1:R; for(int r=t.h[c];r<A;r++) t.B&=~cell(c,r),t.W&=~cell(c,r),t.X&=~cell(c,r); }   // it stands at the upper end of the longer block: that is "in the block"
    else for(int r=A;r<h-2;r++) (who(c,r+2)==1?t.B:t.W)|=cell(c,r);
    if(h>=CAP&&s.f[c]==OPEN) t.f[c]=SEALED; }                                                      // above row CAP further pairs may have been played: from now on the column is only answered
  return true; }
struct Rec{ bool leaf; uint8_t r[21],m[21]; }; static unordered_map<Key,Rec,KH> REC;
static int ONLY=255; // first position: only this White action is claimed
static void visit(const State&s,int depth){ int only=ONLY; ONLY=255;
  if(only==255&&!seen.insert(min(keyOf(s),keyOf(mirrored(s)),less_)).second) return; if(depth>maxDepth) maxDepth=depth; if(only==255) all.push_back(s);
  for(int c=0;c<7;c++){ if(s.f[c]==FLIPPED&&s.h[c]%2==0) fail("tempo flag on an even column"); if(s.f[c]==CLOSED&&s.h[c]<CAP) fail("closed column with unknown cells below the cap"); if(s.h[c]>CAP+1) fail("column too high"); if(s.f[c]==OPEN&&s.h[c]>R+1&&s.h[c]<=R+4) fail("position inside the block"); if(s.f[c]==OPEN&&s.h[c]==R+1&&!((s.B|s.X)&cell(c,R))) fail("White stone at the start of the block"); }
  Cells k=blackCells(s); Set bc=k.all,WP=s.W|s.X,WV=s.W,CV=coveredCells(s); for(int c=0;c<7;c++) if(answered(s,c)){ Set o=own(s,k,c,false); WP|=o; WV|=o&nextCell(s,c); }
  if(realFour(s.B)) fail("black already has four"); if(can(WP,WV,CV)) fail("white may complete a line in answered columns");
  int thr=0; for(int c=0;c<7;c++){ int g; if(!answered(s,c)){ Set x=cell(c,s.h[c]); if(can(WP|x,WV|x,CV)) fail("white wins at once"); if(k.now&x) thr++; } else if(canLeave(s,bc,c,g)){ if(can(WP|cell(c,g),WV,CV)) fail("white wins with the stone that leaves the block"); } }
  uint8_t tag=only==255?rd():'N'; Rec rec; memset(&rec,0xEE,sizeof rec); rec.leaf=tag=='L'; if(rec.leaf&&only==255) REC[keyOf(s)]=rec;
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
    if(imm){nImm++;rec.r[a]=0xFF;continue;}
    int r=rd(),m=rd(); nReply++; rec.r[a]=r; rec.m[a]=m;
    if(r==250){ State low; if(kind!=0||c!=3||m!=0||!lowered(s,low)) fail("answer on top of the centre does not fit"); owed.push_back(low); nPairC++; if(!(keyOf(low)==keyOf(s))) next.push_back(low); continue; }
    if(r<7){ if(!open[r]) fail("reply in a column that is not open"); drop(t,r,0); }
    else if(r<14){ int d=r-7; if(open[d]||!live(t,d)||!oddCol(t,d)||!(t.f[d]==SEALED||(t.f[d]==OPEN&&t.h[d]>=CAP)||inBlock(t,d))) fail("illegal tempo move"); t.f[d]=FLIPPED; nTempo++; }
    else if(r<21){ int d=r-14; if(open[d]||!inBlock(t,d)||t.h[d]!=R) fail("illegal late entry"); late=d; nEnter++; }
    else fail("bad reply code");
    for(int d=0;d<7;d++) if(m>>d&1){ if(t.f[d]!=OPEN) fail("sealing a column twice"); t.f[d]=SEALED; }
    if(late<0){ next.push_back(t); continue; }
    State p=t; drop(p,late,0); if(!realFour(p.B)) next.push_back(p);                                                   // the entry lies in the first row of the block
    p=t; climb(p,late,R+3); drop(p,late,0); if(!realFour(p.B)) next.push_back(p);                                       // right above the block
    p=t; p.X|=cell(late,R); p.h[late]++; p.mix[late]=true; next.push_back(p); }                                         // strictly inside the block
  if(!acts) fail("white is never forced to lose here"); if(only==255) REC[keyOf(s)]=rec; else { auto it=REC.find(keyOf(s)); if(it==REC.end()) REC[keyOf(s)]=rec; else { it->second.leaf=false; it->second.r[only]=rec.r[only]; it->second.m[only]=rec.m[only]; } }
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
struct Plan{ int opt,m,y; unsigned both,bo; Set P,V,U[7],C; };
static bool planOf(const State&s,const Cells&k,Plan&p){ // the same two options as plan(), remembering what is needed to play them
  const Set bc=k.all; Set ow[7],U[7]; unsigned odd=0,frz=0; for(int c=0;c<7;c++){ ow[c]=own(s,k,c,true); U[c]=above(s,c,1,T); if(live(s,c)&&oddCol(s,c)){ odd|=1u<<c; if(poison(s,bc,c)<99) frz|=1u<<c; } }
  Set P=s.W|s.X,V=s.W,C=coveredCells(s); for(int c=0;c<7;c++){ P|=ow[c]; V|=ow[c]&nextCell(s,c); }
  if(frz&&!can(P,V,C)) for(int m=0;m<7;m++) if(frz>>m&1) if(tempo(odd&~frz,frz&~(1u<<m),P,V,U,C,s)){ p.V=V; p.opt=1;p.m=m;p.y=poison(s,bc,m);p.both=odd&~frz;p.bo=frz&~(1u<<m);p.P=P;p.C=C;memcpy(p.U,U,sizeof U);return true; }
  for(int m=0;m<7;m++) if(!answered(s,m)&&s.h[m]%2==0){ int h=s.h[m],y=-1; for(int r=h+2;r<T;r+=2) if((bc&cell(m,r))&&!(r>=R&&r<R+4)){y=r;break;} if(y<0||poison(s,bc,m)<y) continue; Set Q=s.W|s.X,VV=s.W,mine=cell(m,y-1),Um=0; for(int r=h;r<=y-2;r+=2) mine|=cell(m,r); for(int r=h;r<y;r++) Um|=cell(m,r); for(int c=0;c<7;c++) if(c!=m){ Q|=ow[c]; VV|=ow[c]&nextCell(s,c); } Q|=mine; VV|=mine&(cell(m,h)|cell(m,h+1)); Set C2=C&~cell(m,y-1); if(can(Q,VV,C2)) continue; Set U2[7]; memcpy(U2,U,sizeof U); U2[m]=Um; if(tempo((odd&~frz)|(1u<<m),frz,Q,VV,U2,C2,s)){ p.V=VV; p.opt=2;p.m=m;p.y=y;p.both=(odd&~frz)|(1u<<m);p.bo=frz;p.P=Q;p.C=C2;memcpy(p.U,U2,sizeof U2);return true; } }
  return false; }
static bool doubleThreat(const State&s,const Cells&k){ int t=0; for(int c=0;c<7;c++) if(!answered(s,c)&&(k.now&cell(c,s.h[c]))) t++; return t>=2; }
static int WM0=255; static State S0; static long nPlan=0,nExit=0,nLate[3]={0},nFlip=0,nPair=0;
// White plays column c, Black answers by the strategy.  1: Black has won, 0: the game goes on, -1: the strategy failed
struct Side{ State q; bool inPlan; Plan p; int N; };
static int step(RB&g,Side&x,int c,const char*&err){ State&q=x.q; Plan&p=x.p; const int N=x.N; int H=g.H; int row=g.h[c]; g.put(c,1); if(g.four(c,row)){ err="WHITE WINS"; return -1; } if(g.n==7*H){ err="draw"; return -1; }
  int b=g.winning(0); if(b>=0){ g.put(b,0); return 1; }
  int reply=-1; auto follow=[&](){ if(g.h[c]>=H) err="cannot answer above"; else reply=c; };
  if(!x.inPlan){ Key k=keyOf(q); auto itr=REC.find(k); bool mir=false; if(itr==REC.end()){ itr=REC.find(keyOf(mirrored(q))); mir=true; } if(itr==REC.end()){ err="state unknown"; return -1; } 
    if(itr->second.leaf){ Cells bc=blackCells(q); if(!planOf(q,bc,p)){ err=doubleThreat(q,bc)?"double threat but no win":"no plan"; return -1; } x.inPlan=true; nPlan++; }
    else { int a=-1; bool ib=inBlock(q,c); if(q.f[c]==OPEN&&!ib&&q.h[c]<CAP) a=c; else if(q.f[c]==OPEN&&!ib){ if(row+1<H) follow(); else a=7+c; } else if(ib){ int target=q.h[c]==R?R+N:R+N+1; if(row<target) follow(); else a=14+c; } else if(q.f[c]==SEALED){ if(row+1<H) follow(); else a=7+c; } else follow();
      if(err) return -1; if(a>=0){ const Rec&rc=itr->second; bool sym=keyOf(q)==keyOf(mirrored(q)); int la=mir?(a/7)*7+6-a%7:a; if(sym&&la%7>3){ la=(la/7)*7+6-la%7; mir=!mir; } int r=rc.r[la],m=rc.m[la]; if(r==0xEE){ err="action not in the strategy"; return -1; } if(r==0xFF){ err="strategy expected an immediate win"; return -1; } if(r==250){ State low; if(!lowered(q,low)){ err="centre pair does not fit"; return -1; } if(row+1>=H){ err="no cell for the answer in the centre"; return -1; } g.put(3,0); nPair++; if(g.four(3,row+1)) return 1; q=low; x.N+=2; return 0; } if(mir){ r=(r/7)*7+6-r%7; int m2=0; for(int d=0;d<7;d++) if(m>>d&1) m2|=1<<(6-d); m=m2; }
        if(a<7) drop(q,c,1); else if(a<14){ if(q.h[c]<CAP) climb(q,c,CAP-1); q.f[c]=CLOSED; } else { climb(q,c,q.h[c]==R?R+4:R+5); nExit++; }
        int d=r%7; if(r<7) drop(q,d,0); else if(r<14){ q.f[d]=FLIPPED; nFlip++; } else { int e=g.h[d]-R; if(e<0||e>N||e%2){ err="late entry in an unexpected row"; return -1; } if(e==0){ drop(q,d,0); nLate[0]++; } else if(e==N){ climb(q,d,R+3); drop(q,d,0); nLate[2]++; } else { q.X|=cell(d,R); q.h[d]++; q.mix[d]=true; nLate[1]++; } } for(int e=0;e<7;e++) if(m>>e&1) q.f[e]=SEALED; reply=d; } } }
  if(x.inPlan&&reply<0&&!err){ bool need=false; if(p.opt==2&&c==p.m&&(p.both>>c&1)){ int ry=p.y>=R+4?p.y+N-4:p.y; if(row==ry-2) need=true; else follow(); } else if(row+1<H) follow(); else need=true;
    if(need){ if(!(p.both>>c&1)){ err="plan: tempo from an unexpected column"; return -1; } unsigned rest=p.both&~(1u<<c); bool ok=false; for(int f=0;f<7&&!ok;f++) if((rest|p.bo)>>f&1){ Set Q=p.P|p.U[f],VQ=p.V;  if(!flat(Q,p.C)&&tempo(rest&~(1u<<f),p.bo&~(1u<<f),Q,VQ,p.U,p.C,q)){ p.V=VQ; p.both=rest&~(1u<<f); p.bo&=~(1u<<f); p.P=Q; reply=f; ok=true; } } if(!ok){ err="plan: no free move"; return -1; } } }
  if(err) return -1; if(reply<0){ err="no reply"; return -1; } int rr=g.h[reply]; if(!g.put(reply,0)){ err="reply column full"; return -1; } if(g.four(reply,rr)) return 1; if(g.n==7*H){ err="draw"; return -1; } return 0; }
static bool HAVE=false;
static void load(const char*fn){ pos=0; LINES.clear(); seen.clear(); int kind=0; FILE*f=fopen(fn,"rb"); if(!f){puts("no file");exit(2);} fseek(f,0,SEEK_END); D.resize(ftell(f)); rewind(f); if(fread(D.data(),1,D.size(),f)!=D.size()) exit(2); fclose(f);
  if(rd()!='C'||rd()!='4'||rd()!='E'||((kind=rd())!='B'&&kind!='D')) fail("header"); int cap[7]; for(int c=0;c<7;c++) cap[c]=rd(); int hx=0,n0=0,so=0; if(kind=='B'){ hx=rd(); n0=rd(); so=rd(); } int fi=rd(); R=rd(); CAP=cap[0]; LOW=CAP+2; for(int c=0;c<7;c++) if(cap[c]!=CAP) fail("caps"); if(hx||n0||so||fi!=CAP) fail("mode"); if(CAP%2||CAP>14||R%2||R<2||R+4>=CAP) fail("block");
  for(int c=0;c<7;c++) for(int r=0;r<T;r++) for(int k=0;k<4;k++){ int dc=k?1:0,dr=k==0?1:k==1?0:k==2?1:-1,ec=c+3*dc,er=r+3*dr; if(ec>6||er<0||er>=T) continue; Line l; l.s=0; l.vert=k==0; l.low=max(r,er)<R+4; for(int i=0;i<4;i++) l.s|=cell(c+i*dc,r+i*dr); LINES.push_back(l); }
  int n=0,wm=255,b=255; string h; seen.reserve(1<<22); if(kind=='B'){ State s; memset(&s,0,sizeof s); n=rd(); for(int i=0;i<n;i++){ int c=rd(); if(c>6) fail("history"); h+=char('0'+c); drop(s,c,i%2); if(realFour(s.B)||realFour(s.W)) fail("game over in history"); }
  for(int c=0;c<7;c++) for(int r=R;r<min(s.h[c],R+4);r++) if(((s.B&cell(c,r))!=0)!=((r-R)%2==((s.B&cell(c,R))?0:1))) fail("history does not follow the pattern of the block");
  int tr0=rd(); wm=rd(); b=rd(); if(tr0) fail("tower"); if(b!=255&&wm!=255) fail("both b and wm set"); if(b==255){ if(n%2==0) fail("White must be to move"); } else { if(n%2) fail("Black must be to move"); if(b>6||(s.h[b]>=R&&s.h[b]<=R+4)||s.h[b]>=CAP) fail("first move"); drop(s,b,0); }
  if(wm!=255&&wm>20) fail("White action"); ONLY=wm; if(!HAVE){ S0=s; WM0=wm; HAVE=true; } visit(s,0); if(wm!=255&&nReply==0) fail("nothing claimed"); }
  int nRoot=kind=='B'; while(rd()){ nRoot++; State x; memset(&x,0,sizeof x); for(int c=0;c<7;c++){ int hh=rd(),lo=rd(),hi=rd(),f=rd(),mi=rd(),m=lo|hi<<8; if(hh>CAP+1||f>3||mi>1) fail("extra position"); x.h[c]=hh; x.f[c]=f; x.mix[c]=mi; for(int r=0;r<hh;r++){ if(mi&&r>=R&&r<R+4) x.X|=cell(c,r); else if(m>>r&1) x.B|=cell(c,r); else x.W|=cell(c,r); } if(mi&&hh<=R) fail("extra position"); if(hh>R+1) for(int r=R;r<min(hh,R+4);r++) if(!mi&&((x.B&cell(c,r))!=0)!=((r-R)%2==((x.B&cell(c,R))?0:1))) fail("extra position does not follow the pattern of the block"); } if(realFour(x.B)||realFour(x.W)) fail("extra position is over"); visit(x,0); }
  if(pos!=D.size()) fail("extra bytes");
 all.clear(); all.shrink_to_fit(); owed.clear(); }
}
namespace ONE{
// Stand-alone checker for C4E6 certificates (one game history) and C4EC certificates (a list of positions).  It shares no code with the search engine; everything is decided from an explicit list of lines of four.
//
// Claim checked: Black (first player) wins from the given position on the 7 x T board, and on the boards with T+2, T+4, ... rows as well.
// Rows R..R+3 of the T-row board stand for a block of 4, 6, 8, ... rows (all columns have the same block).  Rows 0..R-1 lie below the block, rows R+4..T-1 above it.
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
//               FLIPPED: White may own any higher cell except the top one (an even number of cells was left with White to move there, so Black answers in the last one).   CLOSED: used up.
// The last cell T-1 of an odd column is therefore White's only if White uses this column up, and Black gets a free move for it.  It is checked where that happens (one column at a time).
static int T=0,R=0; static const int W17=18;
static inline Set cell(int c,int r){return (Set)1<<(c*W17+r);}
struct Line{Set s; bool vert,low;}; static vector<Line> LINES;
static vector<uint8_t> D; static size_t pos=0;
static void fail(const char*m){ printf("REJECTED at byte %zu: %s\n",pos,m); exit(1); }
static uint8_t rd(){ if(pos>=D.size()) fail("stream ends early"); return D[pos++]; }
enum{OPEN=0,CLOSED=1,FLIPPED=2,SEALED=3};
struct State{ Set B,W,X; int h[7],f[7]; bool mix[7]; };   // X: unknown cells
struct Key{uint64_t a,b,c,d; bool operator==(const Key&o)const{return a==o.a&&b==o.b&&c==o.c&&d==o.d;}};
struct KH{size_t operator()(const Key&k)const{uint64_t x=k.a*0x9E3779B97F4A7C15ull^(k.b+0x7F4A7C15)*0xC2B2AE3D27D4EB4Full^k.c*0x165667B19E3779F9ull^(k.d+77)*0xD6E8FEB86659FD93ull; x^=x>>29; x*=0xBF58476D1CE4E5B9ull; return x^(x>>32);}};
static unordered_set<Key,KH> seen; static uint64_t nLeaf=0,nNode=0,nStatic=0,nDouble=0,nReply=0,nImm=0,nTempo=0,nJump=0,nEnter=0; static int maxDepth=0;
static bool realFour(Set x){ for(auto&l:LINES) if((x&l.s)==l.s) return true; return false; }
static bool can(Set P,Set V,Set C){ for(auto&l:LINES){ Set t=l.vert?V:P; if((t&l.s)==l.s&&(l.vert||(C&l.s)!=l.s)) return true; } return false; }  // P: cells for slanted/horizontal lines, V: for vertical lines, C: covered cells
static bool flat(Set P,Set C){ for(auto&l:LINES) if(!l.vert&&(P&l.s)==l.s&&(C&l.s)!=l.s) return true; return false; }
static bool inBlock(const State&s,int c){ return s.f[c]==OPEN&&(s.h[c]==R||(s.h[c]==R+1&&((s.B|s.X)&cell(c,R)))); }
static bool answered(const State&s,int c){ return s.f[c]!=OPEN||s.h[c]>=T||inBlock(s,c); }   // no free play here: Black only answers above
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
  occ|=x; k.all&=~occ; k.low&=~occ; k.now&=~occ; return k; }
static int poison(const State&s,Set bc,int c){ if(!live(s,c)) return 99; for(int y=s.h[c]+1;y<T;y+=2) if(bc&cell(c,y)) return y; return 99; }
// cells that White may own above the known part of column c while Black only answers; final: as part of a finished plan (White may also leave the block)
static Set own(const State&s,const Cells&k,int c,bool final){ if(s.f[c]==CLOSED) return 0; if(s.f[c]==FLIPPED) return above(s,c,1,T-1); /* after Black's free move an even number of cells was left, so the top cell is Black's */ // a Black winning cell inside the block that belongs to a line reaching above the block sits higher up on a taller board, so it does not protect the lower end of the block
  int any=poison(s,k.all,c),low=any<R+4?poison(s,k.low,c):any; Set p=above(s,c,2,min(low,min(R+4,T))); if(any>=R+4&&!(inBlock(s,c)&&!final)) p|=above(s,c,2,min(any,T)); if(live(s,c)&&oddCol(s,c)) p&=~cell(c,T-1); /* the last cell of an odd column: only if White uses the column up, see tempo() */ if(s.mix[c]) p|=above(s,c,1,R+4); return p; }
static Set nextCell(const State&s,int c){ return s.h[c]<T&&!(s.mix[c]&&s.h[c]<R+4)?cell(c,s.h[c]):0; }   // cells that can complete a vertical line
static Set coveredCells(const State&s){ Set k=0; for(int c=0;c<7;c++) for(int r=0;r<T;r++) if(r>s.h[c]||(r>0&&(s.B&cell(c,r-1)))||(s.mix[c]&&r>R&&r<R+4)) k|=cell(c,r); return k; }
static bool canLeave(const State&s,Set bc,int c,int&target){ if(!inBlock(s,c)) return false; int h=s.h[c]; target=h==R?R+4:R+5; for(int y=h+1;y<target;y+=2) if(bc&cell(c,y)) return false; return true; }
static bool tempo(unsigned both,unsigned bo,Set P0,Set V0,const Set*U,Set C,const State&s){ for(int w=0;w<7;w++) if(both>>w&1){ unsigned rest=both&~(1u<<w); bool ok=false; Set P=P0,V=V0; if(oddCol(s,w)){ P|=cell(w,T-1); if(s.h[w]==T-1) V|=cell(w,T-1); } /* White has taken the last cell of column w */ if(can(P,V,C)) return false; for(int f=0;f<7&&!ok;f++) if((rest|bo)>>f&1){ Set Q=P|U[f]; if(!flat(Q,C)&&tempo(rest&~(1u<<f),bo&~(1u<<f),Q,V,U,C,s)) ok=true; } if(!ok) return false; } return true; }
static bool plan(const State&s,const Cells&k){ // Black now answers in the same column everywhere and waits for White to run out of moves
  const Set bc=k.all; Set ow[7],U[7]; unsigned odd=0,frz=0; for(int c=0;c<7;c++){ ow[c]=own(s,k,c,true); U[c]=above(s,c,1,T-1); if(live(s,c)&&oddCol(s,c)){ odd|=1u<<c; if(poison(s,bc,c)<99) frz|=1u<<c; } }
  Set P=s.W|s.X,V=s.W,C=coveredCells(s); for(int c=0;c<7;c++){ P|=ow[c]; V|=ow[c]&nextCell(s,c); }
  if(frz&&!can(P,V,C)) for(int m=0;m<7;m++) if(frz>>m&1) if(tempo(odd&~frz,frz&~(1u<<m),P,V,U,C,s)) return true;
  for(int m=0;m<7;m++) if(!answered(s,m)&&s.h[m]%2==0){ int h=s.h[m],y=-1; for(int r=h+2;r<T;r+=2) if((bc&cell(m,r))&&!(r>=R&&r<R+4)){y=r;break;} if(y<0||poison(s,bc,m)<y) continue; Set Q=s.W|s.X,VV=s.W,mine=cell(m,y-1),Um=0; for(int r=h;r<=y-2;r+=2) mine|=cell(m,r); for(int r=h;r<y;r++) Um|=cell(m,r); for(int c=0;c<7;c++) if(c!=m){ Q|=ow[c]; VV|=ow[c]&nextCell(s,c); } Q|=mine; VV|=mine&(cell(m,h)|cell(m,h+1)); Set C2=C&~cell(m,y-1); /* row y-1 may lie on a White stone */ if(can(Q,VV,C2)) continue; Set U2[7]; memcpy(U2,U,sizeof U); U2[m]=Um; if(tempo((odd&~frz)|(1u<<m),frz,Q,VV,U2,C2,s)) return true; }
  return false; }
static Key keyOf(const State&s){ Key k; k.a=k.b=k.c=0; const Set M=((Set)1<<W17)-1; for(int i=0;i<7;i++){ uint64_t v=(uint64_t)((s.B>>(W17*i))&M); if(i<3) k.a=k.a<<W17|v; else if(i<6) k.b=k.b<<W17|v; else k.c=v; } k.d=0; for(int i=0;i<7;i++) k.d=k.d<<8|(uint64_t)(s.h[i]*8+s.f[i]*2+s.mix[i]); return k; }
static State mirrored(const State&s){ const Set M=((Set)1<<W17)-1; State t=s; t.B=t.W=t.X=0; for(int c=0;c<7;c++){ t.X|=((s.X>>(W17*c))&M)<<(W17*(6-c)); t.mix[6-c]=s.mix[c]; t.B|=((s.B>>(W17*c))&M)<<(W17*(6-c)); t.W|=((s.W>>(W17*c))&M)<<(W17*(6-c)); t.h[6-c]=s.h[c]; t.f[6-c]=s.f[c]; } return t; }
static bool less_(const Key&x,const Key&y){ return x.a!=y.a?x.a<y.a:x.b!=y.b?x.b<y.b:x.c!=y.c?x.c<y.c:x.d<y.d; }
static void drop(State&s,int c,int who){ if(s.h[c]>=T) fail("column overflow"); (who?s.W:s.B)|=cell(c,s.h[c]); s.h[c]++; }
static void climb(State&t,int c,int last){ int h=t.h[c]; for(int r=h;r<=last;r++){ if(t.mix[c]&&r<R+4){ t.X|=cell(c,r); t.h[c]++; } else drop(t,c,(r-h)%2?0:1); } }   // White climbs up to row `last`, Black answers each stone
static FILE*LIST=0; // optional second argument: every proved position in which the centre still has its one free cell is written there (for check12)
struct Rec{ bool leaf; uint8_t r[21],m[21]; }; static unordered_map<Key,Rec,KH> REC;
static int ONLY=255; // first position: only this White action is claimed
static void visit(const State&s,int depth){ int only=ONLY; ONLY=255;
  if(only==255&&!seen.insert(min(keyOf(s),keyOf(mirrored(s)),less_)).second) return; if(depth>maxDepth) maxDepth=depth; if(LIST&&s.h[3]==T-1&&(s.f[3]==OPEN||s.f[3]==SEALED)){ bool ok=true; if(ok){ string z="@"; for(int c=0;c<7;c++){ if(c) z+=','; for(int r=0;r<s.h[c];r++) z+=(s.X&cell(c,r))?'x':(s.B&cell(c,r))?'b':'w'; if(s.f[c]==FLIPPED) z+='~'; else if(s.f[c]==CLOSED) z+='C'; else if(s.f[c]==SEALED) z+='*'; } fprintf(LIST,"%s\n",z.c_str()); } }
  for(int c=0;c<7;c++){ if((s.f[c]==CLOSED)&&s.h[c]!=T) fail("closed column is not full"); if(s.f[c]==FLIPPED&&s.h[c]%2==0) fail("flip of an even column"); if(s.f[c]==OPEN&&s.h[c]>R+1&&s.h[c]<=R+4) fail("position inside the block"); if(s.f[c]==OPEN&&s.h[c]==R+1&&!((s.B|s.X)&cell(c,R))) fail("White stone at the start of the block"); }
  Cells k=blackCells(s); Set bc=k.all,WP=s.W|s.X,WV=s.W,CV=coveredCells(s); for(int c=0;c<7;c++) if(answered(s,c)){ Set o=own(s,k,c,false); WP|=o; WV|=o&nextCell(s,c); }
  if(realFour(s.B)) fail("black already has four"); if(can(WP,WV,CV)) fail("white may complete a line in answered columns");
  int thr=0; for(int c=0;c<7;c++){ int g; if(!answered(s,c)){ Set x=cell(c,s.h[c]); if(can(WP|x,WV|x,CV)) fail("white wins at once"); if(k.now&x) thr++; } else if(canLeave(s,bc,c,g)){ if(can(WP|cell(c,g),WV,CV)) fail("white wins with the stone that leaves the block"); } }
  for(int c=0;c<7;c++) if(s.f[c]==SEALED&&live(s,c)&&oddCol(s,c)&&poison(s,bc,c)==99&&can(WP|cell(c,T-1),WV|(s.h[c]==T-1?cell(c,T-1):0),CV)) fail("white wins with the last cell of an odd column");
  uint8_t tag=only==255?rd():'N'; Rec rec; memset(&rec,0xEE,sizeof rec); rec.leaf=tag=='L'; if(rec.leaf&&only==255) REC[keyOf(s)]=rec;
  if(tag=='L'){ nLeaf++; if(thr>=2){nDouble++;return;} if(!plan(s,k)) fail("leaf not justified"); nStatic++; return; }
  if(tag!='N') fail("bad tag"); nNode++; State ms=mirrored(s); bool sym=keyOf(s)==keyOf(ms); int acts=0; vector<State> next;
  for(int a=0;a<21;a++){ int c=a%7,kind=a/7,target=0,late=-1; State t=s; int fresh=-1; bool legal;
    if(kind==0) legal=!answered(s,c); else if(kind==1) legal=s.f[c]==SEALED&&live(s,c)&&oddCol(s,c)&&poison(s,bc,c)==99; else legal=canLeave(s,bc,c,target);
    if(!legal) continue; acts++; if(only!=255){ if(a!=only) continue; } else if(sym&&c>3) continue;
    if(kind==0){ drop(t,c,1); if(t.h[c]==R) fresh=c; }
    else if(kind==1){ climb(t,c,T-1); t.f[c]=CLOSED; }                        // White used the column up; Black answered every other time
    else { climb(t,c,target); nJump++; }                                    // White climbed through the block and has just left it
    bool open[7]; Set b2=blackCells(t).now; bool imm=false; for(int d=0;d<7;d++){ open[d]=t.f[d]==OPEN&&t.h[d]<T&&(!inBlock(t,d)||d==fresh); if(open[d]&&(b2&cell(d,t.h[d]))) imm=true; }
    if(realFour(t.B)) fail("black four inside the block was not noticed");
    if(imm){nImm++;rec.r[a]=0xFF;continue;}
    int r=rd(),m=rd(); nReply++; rec.r[a]=r; rec.m[a]=m;
    if(r<7){ if(!open[r]) fail("reply in a column that is not open"); drop(t,r,0); }
    else if(r<14){ int d=r-7; if(open[d]||!live(t,d)||!oddCol(t,d)||!(t.f[d]==SEALED||inBlock(t,d))) fail("illegal tempo move"); t.f[d]=FLIPPED; nTempo++; }
    else if(r<21){ int d=r-14; if(open[d]||!inBlock(t,d)||t.h[d]!=R) fail("illegal late entry"); late=d; nEnter++; }
    else fail("bad reply code");
    for(int d=0;d<7;d++) if(m>>d&1){ if(t.f[d]!=OPEN) fail("sealing a column twice"); t.f[d]=SEALED; }
    if(late<0){ next.push_back(t); continue; }
    State p=t; drop(p,late,0); if(!realFour(p.B)) next.push_back(p);                                                   // the entry lies in the first row of the block
    p=t; climb(p,late,R+3); drop(p,late,0); if(!realFour(p.B)) next.push_back(p);                                       // right above the block
    p=t; p.X|=cell(late,R); p.h[late]++; p.mix[late]=true; next.push_back(p); }                                         // strictly inside the block
  if(!acts) fail("white is never forced to lose here"); if(only==255) REC[keyOf(s)]=rec; else { auto it=REC.find(keyOf(s)); if(it==REC.end()) REC[keyOf(s)]=rec; else { it->second.leaf=false; it->second.r[only]=rec.r[only]; it->second.m[only]=rec.m[only]; } }
  for(const State&t:next) visit(t,depth+1); }
struct Plan{ int opt,m,y; unsigned both,bo; Set P,V,U[7],C; };
static bool planOf(const State&s,const Cells&k,Plan&p){ // the same two options as plan(), remembering what is needed to play them
  const Set bc=k.all; Set ow[7],U[7]; unsigned odd=0,frz=0; for(int c=0;c<7;c++){ ow[c]=own(s,k,c,true); U[c]=above(s,c,1,T-1); if(live(s,c)&&oddCol(s,c)){ odd|=1u<<c; if(poison(s,bc,c)<99) frz|=1u<<c; } }
  Set P=s.W|s.X,V=s.W,C=coveredCells(s); for(int c=0;c<7;c++){ P|=ow[c]; V|=ow[c]&nextCell(s,c); }
  if(frz&&!can(P,V,C)) for(int m=0;m<7;m++) if(frz>>m&1) if(tempo(odd&~frz,frz&~(1u<<m),P,V,U,C,s)){ p.V=V; p.opt=1;p.m=m;p.y=poison(s,bc,m);p.both=odd&~frz;p.bo=frz&~(1u<<m);p.P=P;p.C=C;memcpy(p.U,U,sizeof U);return true; }
  for(int m=0;m<7;m++) if(!answered(s,m)&&s.h[m]%2==0){ int h=s.h[m],y=-1; for(int r=h+2;r<T;r+=2) if((bc&cell(m,r))&&!(r>=R&&r<R+4)){y=r;break;} if(y<0||poison(s,bc,m)<y) continue; Set Q=s.W|s.X,VV=s.W,mine=cell(m,y-1),Um=0; for(int r=h;r<=y-2;r+=2) mine|=cell(m,r); for(int r=h;r<y;r++) Um|=cell(m,r); for(int c=0;c<7;c++) if(c!=m){ Q|=ow[c]; VV|=ow[c]&nextCell(s,c); } Q|=mine; VV|=mine&(cell(m,h)|cell(m,h+1)); Set C2=C&~cell(m,y-1); if(can(Q,VV,C2)) continue; Set U2[7]; memcpy(U2,U,sizeof U); U2[m]=Um; if(tempo((odd&~frz)|(1u<<m),frz,Q,VV,U2,C2,s)){ p.V=VV; p.opt=2;p.m=m;p.y=y;p.both=(odd&~frz)|(1u<<m);p.bo=frz;p.P=Q;p.C=C2;memcpy(p.U,U2,sizeof U2);return true; } }
  return false; }
static bool doubleThreat(const State&s,const Cells&k){ int t=0; for(int c=0;c<7;c++) if(!answered(s,c)&&(k.now&cell(c,s.h[c]))) t++; return t>=2; }
static int WM0=255; static State S0; static long nPlan=0,nExit=0,nLate[3]={0},nFlip=0,nPair=0;
// White plays column c, Black answers by the strategy.  1: Black has won, 0: the game goes on, -1: the strategy failed
struct Side{ State q; bool inPlan; Plan p; int N; };
static int step(RB&g,Side&x,int c,const char*&err){ State&q=x.q; Plan&p=x.p; const int N=x.N; int H=g.H; int row=g.h[c]; g.put(c,1); if(g.four(c,row)){ err="WHITE WINS"; return -1; } if(g.n==7*H){ err="draw"; return -1; }
  int b=g.winning(0); if(b>=0){ g.put(b,0); return 1; }
  int reply=-1; auto follow=[&](){ if(g.h[c]>=H) err="cannot answer above"; else reply=c; };
  if(!x.inPlan){ Key k=keyOf(q); auto itr=REC.find(k); bool mir=false; if(itr==REC.end()){ itr=REC.find(keyOf(mirrored(q))); mir=true; } if(itr==REC.end()){ err="state unknown"; return -1; } 
    if(itr->second.leaf){ Cells bc=blackCells(q); if(!planOf(q,bc,p)){ err=doubleThreat(q,bc)?"double threat but no win":"no plan"; return -1; } x.inPlan=true; nPlan++; }
    else { int a=-1; bool ib=inBlock(q,c); if(q.f[c]==OPEN&&!ib) a=c; else if(ib){ int target=q.h[c]==R?R+N:R+N+1; if(row<target) follow(); else a=14+c; } else if(q.f[c]==SEALED){ if(row+1<H) follow(); else a=7+c; } else follow();
      if(err) return -1; if(a>=0){ const Rec&rc=itr->second; bool sym=keyOf(q)==keyOf(mirrored(q)); int la=mir?(a/7)*7+6-a%7:a; if(sym&&la%7>3){ la=(la/7)*7+6-la%7; mir=!mir; } int r=rc.r[la],m=rc.m[la]; if(r==0xEE){ err="action not in the strategy"; return -1; } if(r==0xFF){ err="strategy expected an immediate win"; return -1; } if(mir){ r=(r/7)*7+6-r%7; int m2=0; for(int d=0;d<7;d++) if(m>>d&1) m2|=1<<(6-d); m=m2; }
        if(a<7) drop(q,c,1); else if(a<14){ climb(q,c,T-1); q.f[c]=CLOSED; } else { climb(q,c,q.h[c]==R?R+4:R+5); nExit++; }
        int d=r%7; if(r<7) drop(q,d,0); else if(r<14){ q.f[d]=FLIPPED; nFlip++; } else { int e=g.h[d]-R; if(e<0||e>N||e%2){ err="late entry in an unexpected row"; return -1; } if(e==0){ drop(q,d,0); nLate[0]++; } else if(e==N){ climb(q,d,R+3); drop(q,d,0); nLate[2]++; } else { q.X|=cell(d,R); q.h[d]++; q.mix[d]=true; nLate[1]++; } } for(int e=0;e<7;e++) if(m>>e&1) q.f[e]=SEALED; reply=d; } } }
  if(x.inPlan&&reply<0&&!err){ bool need=false; if(p.opt==2&&c==p.m&&(p.both>>c&1)){ int ry=p.y>=R+4?p.y+N-4:p.y; if(row==ry-2) need=true; else follow(); } else if(row+1<H) follow(); else need=true;
    if(need){ if(!(p.both>>c&1)){ err="plan: tempo from an unexpected column"; return -1; } unsigned rest=p.both&~(1u<<c); bool ok=false; for(int f=0;f<7&&!ok;f++) if((rest|p.bo)>>f&1){ Set Q=p.P|p.U[f],VQ=p.V; if(oddCol(q,c)){ Q|=cell(c,T-1); if(q.h[c]==T-1) VQ|=cell(c,T-1); }  if(!flat(Q,p.C)&&tempo(rest&~(1u<<f),p.bo&~(1u<<f),Q,VQ,p.U,p.C,q)){ p.V=VQ; p.both=rest&~(1u<<f); p.bo&=~(1u<<f); p.P=Q; reply=f; ok=true; } } if(!ok){ err="plan: no free move"; return -1; } } }
  if(err) return -1; if(reply<0){ err="no reply"; return -1; } int rr=g.h[reply]; if(!g.put(reply,0)){ err="reply column full"; return -1; } if(g.four(reply,rr)) return 1; if(g.n==7*H){ err="draw"; return -1; } return 0; }
static void load(const char*fn){ pos=0; LINES.clear(); seen.clear(); FILE*f=fopen(fn,"rb"); if(!f){puts("no file");exit(2);} fseek(f,0,SEEK_END); D.resize(ftell(f)); rewind(f); if(fread(D.data(),1,D.size(),f)!=D.size()) exit(2); fclose(f);
  if(rd()!='C'||rd()!='4'||rd()!='E') fail("header"); const int kind=rd(); if(kind!='6'&&kind!='C') fail("header"); int cap[7]; for(int c=0;c<7;c++) cap[c]=rd(); T=rd(); int n0=0,so=0,fi=T; if(kind=='6'){ n0=rd(); so=rd(); fi=rd(); } R=rd(); for(int c=0;c<7;c++) if(cap[c]!=T) fail("caps"); if(n0||so||fi!=T) fail("mode"); if(T%2||T>18||R%2||R<2||R+4>=T) fail("block");
  for(int c=0;c<7;c++) for(int r=0;r<T;r++) for(int k=0;k<4;k++){ int dc=k?1:0,dr=k==0?1:k==1?0:k==2?1:-1,ec=c+3*dc,er=r+3*dr; if(ec>6||er<0||er>=T) continue; Line l; l.s=0; l.vert=k==0; l.low=max(r,er)<R+4; for(int i=0;i<4;i++) l.s|=cell(c+i*dc,r+i*dr); LINES.push_back(l); }
  seen.reserve(1<<22);
  if(kind=='C'){ // a list of explicit positions, White to move; every one of them is claimed
    int nRoot=0; while(rd()){ nRoot++; State x; memset(&x,0,sizeof x); int stones=0; for(int c=0;c<7;c++){ int hh=rd(),lo=rd(),hi=rd(),f=rd(),mi=rd(),m=lo|hi<<8; if(hh>T||f>3||mi>1) fail("position in the list"); x.h[c]=hh; x.f[c]=f; x.mix[c]=mi; stones+=hh; for(int r=0;r<hh;r++){ if(mi&&r>=R&&r<R+4) x.X|=cell(c,r); else if(m>>r&1) x.B|=cell(c,r); else x.W|=cell(c,r); } if(mi&&hh<=R) fail("position in the list"); if(hh>R+1&&!mi) for(int r=R;r<min(hh,R+4);r++) if(((x.B&cell(c,r))!=0)!=((r-R)%2==((x.B&cell(c,R))?0:1))) fail("a position in the list does not follow the pattern of the block"); }
      if(realFour(x.B)||realFour(x.W)) fail("a position in the list is over"); visit(x,0); }
 if(pos!=D.size()) fail("extra bytes"); return; }
  State s; memset(&s,0,sizeof s); int n=rd(); string h; for(int i=0;i<n;i++){ int c=rd(); if(c>6) fail("history"); h+=char('0'+c); drop(s,c,i%2); if(realFour(s.B)||realFour(s.W)) fail("game over in history"); }
  for(int c=0;c<7;c++) for(int r=R;r<min(s.h[c],R+4);r++) if(((s.B&cell(c,r))!=0)!=((r-R)%2==((s.B&cell(c,R))?0:1))) fail("history does not follow the pattern of the block");
  int tr0=rd(),wm=rd(),b=rd(); if(tr0) fail("tower"); if(b!=255&&wm!=255) fail("both b and wm set"); if(b==255){ if(n%2==0) fail("White must be to move"); } else { if(n%2) fail("Black must be to move"); if(b>6||(s.h[b]>=R&&s.h[b]<=R+4)) fail("first move"); drop(s,b,0); }
  if(wm!=255&&wm>20) fail("White action"); ONLY=wm; visit(s,0); if(wm!=255&&nReply==0) fail("nothing claimed"); if(pos!=D.size()) fail("extra bytes");
 }
}


namespace ONE8{
static int T=0,R=0; static const int W17=18;
static inline Set cell(int c,int r){return (Set)1<<(c*W17+r);}
struct Line{Set s; bool vert,low,upper;}; static vector<Line> LINES;
static vector<uint8_t> D; static size_t pos=0;
static void fail(const char*m){ printf("ONE8 REJECTED at byte %zu: %s\n",pos,m); exit(1); }
static uint8_t rd(){ if(pos>=D.size()) fail("stream ends early"); return D[pos++]; }
enum{OPEN=0,CLOSED=1,FLIPPED=2,SEALED=3};
struct State{ Set B,W,X; int h[7],f[7]; int mix[7]; };
struct Key{uint64_t a,b,c,d; bool operator==(const Key&o)const{return a==o.a&&b==o.b&&c==o.c&&d==o.d;}};
struct KH{size_t operator()(const Key&k)const{uint64_t x=k.a*0x9E3779B97F4A7C15ull^(k.b+0x7F4A7C15)*0xC2B2AE3D27D4EB4Full^k.c*0x165667B19E3779F9ull^(k.d+77)*0xD6E8FEB86659FD93ull; x^=x>>29; x*=0xBF58476D1CE4E5B9ull; return x^(x>>32);}};
static unordered_set<Key,KH> seen; static uint64_t nLeaf=0,nNode=0,nStatic=0,nDouble=0,nReply=0,nImm=0,nTempo=0,nJump=0,nEnter=0,nFreeC=0; static int maxDepth=0;
static bool twoBlack(const State&s,int c){ return (s.B&cell(c,R))&&(s.B&cell(c,R+1)); }
static Set earlyMask(const State&s){ Set e=0; for(int c=0;c<7;c++) if(s.h[c]==R+2&&twoBlack(s,c)) e|=cell(c,R+1); return e; }
static Set twoBlackUpperW(const State&s){ Set w=0; for(int c=0;c<7;c++) if(twoBlack(s,c)) w|=cell(c,R); return w; }
static bool realFour(Set x){ for(auto&l:LINES) if((x&l.s)==l.s) return true; return false; }
static bool realFourState(const State&s){ Set e=earlyMask(s); for(auto&l:LINES) if((s.B&l.s)==l.s&&(l.low||(l.s&e)==0)) return true; return false; }
static bool can(Set P,Set V,Set C){ for(auto&l:LINES){ Set t=l.vert?V:P; if((t&l.s)==l.s&&(l.vert||(C&l.s)!=l.s)) return true; } return false; }
static bool canUpperExtra(Set P,Set tbW,Set C){ if(!tbW) return false; Set Pu=P|tbW,Cu=C|tbW; for(auto&l:LINES) if(!l.vert&&l.upper&&(Pu&l.s)==l.s&&(Cu&l.s)!=l.s) return true; return false; }
static bool flat(Set P,Set C){ for(auto&l:LINES) if(!l.vert&&(P&l.s)==l.s&&(C&l.s)!=l.s) return true; return false; }
static bool inBlock(const State&s,int c){ return s.f[c]==OPEN&&(s.h[c]==R||(s.h[c]==R+1&&((s.B|s.X)&cell(c,R)))||(s.h[c]==R+2&&((s.X&cell(c,R+1))||twoBlack(s,c)))); }
static bool answered(const State&s,int c){ return s.f[c]!=OPEN||s.h[c]>=T||inBlock(s,c); }
static bool live(const State&s,int c){ return (s.f[c]==OPEN||s.f[c]==SEALED)&&s.h[c]<T; }
static bool oddCol(const State&s,int c){ return s.h[c]%2==1; }
static Set above(const State&s,int c,int step,int top){ Set p=0; for(int r=s.h[c];r<top;r+=step) p|=cell(c,r); return p; }
static Set rowsFrom(int a,int b){ Set p=0; for(int c=0;c<7;c++) for(int r=max(a,0);r<min(b,T);r++) p|=cell(c,r); return p; }
static Set completes(Set black){ Set z=0; for(auto&l:LINES){ Set m=l.s&~black; if(m&&(m&(m-1))==0) z|=m; } return z; }
struct Cells{ Set all,low,now; };
static Cells blackCells(const State&s){ Set occ=s.B|s.W|s.X,x=0; Cells k; bool any=false; for(int c=0;c<7;c++) if(s.mix[c]){ any=true; for(int r=R;r<R+4;r++) x|=cell(c,r); }
  const Set lower=rowsFrom(0,R+4),blk=rowsFrom(R,R+4); Set low=0,top=0,passed=0,early=0,mid=0; for(int c=0;c<7;c++){ bool out=s.h[c]>=R+5; int m=s.mix[c];
    if(out) for(int r=R;r<R+4;r++) if(!(r==R&&twoBlack(s,c))) passed|=cell(c,r); if(s.h[c]==R+2&&twoBlack(s,c)){ early|=cell(c,R+1); any=true; }
    if(m==1||m==3) low|=cell(c,R+1); if(m==2) low|=cell(c,R)|cell(c,R+2); if(out&&m==1) top|=cell(c,R+2); if(out&&m>=2) top|=cell(c,R+3); }
  k.all=k.now=completes(s.B&~early); k.low=completes((s.B&lower)|low)&lower;
  if(any){ for(int c=0;c<7;c++) if(s.mix[c]==1||s.mix[c]==2) mid|=completes((s.B&passed)|cell(c,R+2)|(s.mix[c]==2?cell(c,R+3):0))&blk; Set up=completes((s.B&~early&rowsFrom(R+1,T))|top); k.now|=k.low|(up&~blk); k.all|=k.low|mid|up; }
  occ|=x; k.all&=~occ; k.low&=~occ; k.now&=~occ; return k; }
static int poison(const State&s,Set bc,int c){ if(!live(s,c)) return 99; for(int y=s.h[c]+1;y<T;y+=2) if(bc&cell(c,y)) return y; return 99; }
static Set own(const State&s,const Cells&k,int c,bool final){ if(s.f[c]==CLOSED) return 0; if(s.f[c]==FLIPPED) return above(s,c,1,T-1);
  int any=poison(s,k.all,c),low=any<R+4?poison(s,k.low,c):any; Set p=above(s,c,2,min(low,min(R+4,T))); if(any>=R+4&&!(inBlock(s,c)&&!final)) p|=above(s,c,2,min(any,T)); if(live(s,c)&&oddCol(s,c)) p&=~cell(c,T-1); if(s.mix[c]) p|=above(s,c,1,R+4); return p; }
static Set nextCell(const State&s,int c){ return s.h[c]<T&&!(s.mix[c]&&s.h[c]<R+4)?cell(c,s.h[c]):0; }
static Set coveredCells(const State&s){ Set k=0; for(int c=0;c<7;c++) for(int r=0;r<T;r++) if(r>s.h[c]||(r>0&&(s.B&cell(c,r-1)))||(s.mix[c]&&r>R&&r<R+4)) k|=cell(c,r); return k; }
static bool canLeave(const State&s,Set bc,int c,int&target){ if(!inBlock(s,c)) return false; int h=s.h[c]; target=h==R+1?R+5:R+4; for(int y=h+1;y<target;y+=2) if(bc&cell(c,y)) return false; return true; }
static bool tempo(unsigned both,unsigned bo,Set P0,Set V0,const Set*U,Set C,Set tbW,const State&s){ for(int w=0;w<7;w++) if(both>>w&1){ unsigned rest=both&~(1u<<w); bool ok=false; Set P=P0,V=V0; if(oddCol(s,w)){ P|=cell(w,T-1); if(s.h[w]==T-1) V|=cell(w,T-1); } if(can(P,V,C)||canUpperExtra(P,tbW,C)) return false; for(int f=0;f<7&&!ok;f++) if((rest|bo)>>f&1){ Set Q=P|U[f]; if(!flat(Q,C)&&!canUpperExtra(Q,tbW,C)&&tempo(rest&~(1u<<f),bo&~(1u<<f),Q,V,U,C,tbW,s)) ok=true; } if(!ok) return false; } return true; }
static bool plan(const State&s,const Cells&k){
  const Set bc=k.all,tbW=twoBlackUpperW(s); Set ow[7],U[7]; unsigned odd=0,frz=0; for(int c=0;c<7;c++){ ow[c]=own(s,k,c,true); U[c]=above(s,c,1,T-1); if(live(s,c)&&oddCol(s,c)){ odd|=1u<<c; if(poison(s,bc,c)<99) frz|=1u<<c; } }
  Set P=s.W|s.X,V=s.W,C=coveredCells(s); for(int c=0;c<7;c++){ P|=ow[c]; V|=ow[c]&nextCell(s,c); }
  if(frz&&!can(P,V,C)&&!canUpperExtra(P,tbW,C)) for(int m=0;m<7;m++) if(frz>>m&1) if(tempo(odd&~frz,frz&~(1u<<m),P,V,U,C,tbW,s)) return true;
  for(int m=0;m<7;m++) if(!answered(s,m)&&s.h[m]%2==0){ int h=s.h[m],y=-1; for(int r=h+2;r<T;r+=2) if((bc&cell(m,r))&&!(r>=R&&r<R+4)){y=r;break;} if(y<0||poison(s,bc,m)<y) continue; Set Q=s.W|s.X,VV=s.W,mine=cell(m,y-1),Um=0; for(int r=h;r<=y-2;r+=2) mine|=cell(m,r); for(int r=h;r<y;r++) Um|=cell(m,r); for(int c=0;c<7;c++) if(c!=m){ Q|=ow[c]; VV|=ow[c]&nextCell(s,c); } Q|=mine; VV|=mine&(cell(m,h)|cell(m,h+1)); Set C2=C&~cell(m,y-1); if(can(Q,VV,C2)||canUpperExtra(Q,tbW,C2)) continue; Set U2[7]; memcpy(U2,U,sizeof U); U2[m]=Um; if(tempo((odd&~frz)|(1u<<m),frz,Q,VV,U2,C2,tbW,s)) return true; }
  return false; }
static Key keyOf(const State&s){ Key k; k.a=k.b=k.c=0; const Set M=((Set)1<<W17)-1; for(int i=0;i<7;i++){ uint64_t v=(uint64_t)((s.B>>(W17*i))&M); if(i<3) k.a=k.a<<W17|v; else if(i<6) k.b=k.b<<W17|v; else k.c=v; } k.d=0; for(int i=0;i<7;i++) k.d=k.d<<9|(uint64_t)(s.h[i]*16+s.f[i]*4+s.mix[i]); return k; }
static State mirrored(const State&s){ const Set M=((Set)1<<W17)-1; State t=s; t.B=t.W=t.X=0; for(int c=0;c<7;c++){ t.X|=((s.X>>(W17*c))&M)<<(W17*(6-c)); t.mix[6-c]=s.mix[c]; t.B|=((s.B>>(W17*c))&M)<<(W17*(6-c)); t.W|=((s.W>>(W17*c))&M)<<(W17*(6-c)); t.h[6-c]=s.h[c]; t.f[6-c]=s.f[c]; } return t; }
static bool less_(const Key&x,const Key&y){ return x.a!=y.a?x.a<y.a:x.b!=y.b?x.b<y.b:x.c!=y.c?x.c<y.c:x.d<y.d; }
static void drop(State&s,int c,int who){ if(s.h[c]>=T) fail("column overflow"); (who?s.W:s.B)|=cell(c,s.h[c]); s.h[c]++; }
static void climb(State&t,int c,int last){ int h=t.h[c]; for(int r=h;r<=last;r++){ if(t.mix[c]&&r<R+4){ t.X|=cell(c,r); t.h[c]++; } else drop(t,c,(r-h)%2?0:1); } }
struct Rec{ bool leaf; uint8_t r[21],m[21]; }; static unordered_map<Key,Rec,KH> REC;
static int ONLY=255;
static void visit(const State&s,int depth){ int only=ONLY; ONLY=255;
  if(only==255&&!seen.insert(min(keyOf(s),keyOf(mirrored(s)),less_)).second) return; if(depth>maxDepth) maxDepth=depth;
  for(int c=0;c<7;c++){ if((s.f[c]==CLOSED)&&s.h[c]!=T) fail("closed column is not full"); if(s.f[c]==FLIPPED&&s.h[c]%2==0) fail("flip of an even column"); if(s.f[c]==OPEN&&s.h[c]>R+1&&s.h[c]<=R+4&&!inBlock(s,c)) fail("position inside the block"); if(s.f[c]==OPEN&&s.h[c]==R+1&&!((s.B|s.X)&cell(c,R))) fail("White stone at the start of the block"); }
  Cells k=blackCells(s); Set bc=k.all,WP=s.W|s.X,WV=s.W,CV=coveredCells(s),tbW=twoBlackUpperW(s); for(int c=0;c<7;c++) if(answered(s,c)){ Set o=own(s,k,c,false); WP|=o; WV|=o&nextCell(s,c); }
  if(realFourState(s)) fail("black already has four"); if(can(WP,WV,CV)||canUpperExtra(WP,tbW,CV)) fail("white may complete a line in answered columns");
  int thr=0; for(int c=0;c<7;c++){ int g; if(!answered(s,c)){ Set x=cell(c,s.h[c]); if(can(WP|x,WV|x,CV)||canUpperExtra(WP|x,tbW,CV)) fail("white wins at once"); if(k.now&x) thr++; } else if(canLeave(s,bc,c,g)){ if(can(WP|cell(c,g),WV,CV)||canUpperExtra(WP|cell(c,g),tbW,CV)) fail("white wins with the stone that leaves the block"); } }
  for(int c=0;c<7;c++) if(s.f[c]==SEALED&&live(s,c)&&oddCol(s,c)&&poison(s,bc,c)==99&&(can(WP|cell(c,T-1),WV|(s.h[c]==T-1?cell(c,T-1):0),CV)||canUpperExtra(WP|cell(c,T-1),tbW,CV))) fail("white wins with the last cell of an odd column");
  uint8_t tag=only==255?rd():'N'; Rec rec; memset(&rec,0xEE,sizeof rec); rec.leaf=tag=='L'; if(rec.leaf&&only==255) REC[keyOf(s)]=rec;
  if(tag=='L'){ nLeaf++; if(thr>=2){nDouble++;return;} if(!plan(s,k)) fail("leaf not justified"); nStatic++; return; }
  if(tag!='N') fail("bad tag"); nNode++; State ms=mirrored(s); bool sym=keyOf(s)==keyOf(ms); int acts=0; vector<State> next;
  for(int a=0;a<21;a++){ int c=a%7,kind=a/7,target=0,late=-1,free_=-1; State t=s; int fresh=-1; bool legal;
    if(kind==0) legal=!answered(s,c); else if(kind==1) legal=s.f[c]==SEALED&&live(s,c)&&oddCol(s,c)&&poison(s,bc,c)==99; else legal=canLeave(s,bc,c,target);
    if(!legal) continue; acts++; if(only!=255){ if(a!=only) continue; } else if(sym&&c>3) continue;
    if(kind==0){ drop(t,c,1); if(t.h[c]==R) fresh=c; }
    else if(kind==1){ climb(t,c,T-1); t.f[c]=CLOSED; }
    else { climb(t,c,target); nJump++; }
    bool open[7]; Set b2=blackCells(t).now; bool imm=false; for(int d=0;d<7;d++){ open[d]=t.f[d]==OPEN&&t.h[d]<T&&(!inBlock(t,d)||d==fresh); if(open[d]&&(b2&cell(d,t.h[d]))) imm=true; }
    if(realFourState(t)) fail("black four inside the block was not noticed");
    if(imm){nImm++;rec.r[a]=0xFF;continue;}
    int r=rd(),m=rd(); nReply++; rec.r[a]=r; rec.m[a]=m;
    if(r<7){ if(!open[r]) fail("reply in a column that is not open"); drop(t,r,0); }
    else if(r<14){ int d=r-7; if(open[d]||!live(t,d)||!oddCol(t,d)||!(t.f[d]==SEALED||inBlock(t,d))) fail("illegal tempo move"); t.f[d]=FLIPPED; nTempo++; }
    else if(r<21){ int d=r-14; if(open[d]||!inBlock(t,d)||t.h[d]!=R) fail("illegal late entry"); late=d; nEnter++; if(t.mix[d]) fail("entry into a mixed column"); }
    else if(r<28){ int d=r-21; if(open[d]||!inBlock(t,d)||t.h[d]!=R+1) fail("illegal free move in the block"); free_=d; nFreeC++; }
    else fail("bad reply code");
    for(int d=0;d<7;d++) if(m>>d&1){ if(t.f[d]!=OPEN) fail("sealing a column twice"); t.f[d]=SEALED; }
    if(free_>=0){ int d=free_; State p=t;
      if(!t.mix[d]){ drop(p,d,0); if(!realFourState(p)) next.push_back(p); }
      p=t; climb(p,d,R+4); drop(p,d,0); if(!realFourState(p)) next.push_back(p);
      p=t; p.B&=~cell(d,R); p.X|=cell(d,R)|cell(d,R+1); p.h[d]=R+2; p.mix[d]|=2; next.push_back(p); continue; }
    if(late<0){ next.push_back(t); continue; }
    State p=t; drop(p,late,0); if(!realFourState(p)) next.push_back(p);
    p=t; climb(p,late,R+3); drop(p,late,0); if(!realFourState(p)) next.push_back(p);
    p=t; p.X|=cell(late,R); p.h[late]++; p.mix[late]=1; next.push_back(p); }
  if(!acts) fail("white is never forced to lose here");
  if(only==255) REC[keyOf(s)]=rec;
  for(const State&t:next) visit(t,depth+1); }
struct Plan{ int opt,m,y; unsigned both,bo; Set P,V,U[7],C,tbW; };
static bool planOf(const State&s,const Cells&k,Plan&p){
  const Set bc=k.all,tbW=twoBlackUpperW(s); Set ow[7],U[7]; unsigned odd=0,frz=0; for(int c=0;c<7;c++){ ow[c]=own(s,k,c,true); U[c]=above(s,c,1,T-1); if(live(s,c)&&oddCol(s,c)){ odd|=1u<<c; if(poison(s,bc,c)<99) frz|=1u<<c; } }
  Set P=s.W|s.X,V=s.W,C=coveredCells(s); for(int c=0;c<7;c++){ P|=ow[c]; V|=ow[c]&nextCell(s,c); }
  if(frz&&!can(P,V,C)&&!canUpperExtra(P,tbW,C)) for(int m=0;m<7;m++) if(frz>>m&1) if(tempo(odd&~frz,frz&~(1u<<m),P,V,U,C,tbW,s)){ p.V=V; p.opt=1;p.m=m;p.y=poison(s,bc,m);p.both=odd&~frz;p.bo=frz&~(1u<<m);p.P=P;p.C=C;p.tbW=tbW;memcpy(p.U,U,sizeof U);return true; }
  for(int m=0;m<7;m++) if(!answered(s,m)&&s.h[m]%2==0){ int h=s.h[m],y=-1; for(int r=h+2;r<T;r+=2) if((bc&cell(m,r))&&!(r>=R&&r<R+4)){y=r;break;} if(y<0||poison(s,bc,m)<y) continue; Set Q=s.W|s.X,VV=s.W,mine=cell(m,y-1),Um=0; for(int r=h;r<=y-2;r+=2) mine|=cell(m,r); for(int r=h;r<y;r++) Um|=cell(m,r); for(int c=0;c<7;c++) if(c!=m){ Q|=ow[c]; VV|=ow[c]&nextCell(s,c); } Q|=mine; VV|=mine&(cell(m,h)|cell(m,h+1)); Set C2=C&~cell(m,y-1); if(can(Q,VV,C2)||canUpperExtra(Q,tbW,C2)) continue; Set U2[7]; memcpy(U2,U,sizeof U); U2[m]=Um; if(tempo((odd&~frz)|(1u<<m),frz,Q,VV,U2,C2,tbW,s)){ p.V=VV; p.opt=2;p.m=m;p.y=y;p.both=(odd&~frz)|(1u<<m);p.bo=frz;p.P=Q;p.C=C2;p.tbW=tbW;memcpy(p.U,U2,sizeof U2);return true; } }
  return false; }
static bool doubleThreat(const State&s,const Cells&k){ int t=0; for(int c=0;c<7;c++) if(!answered(s,c)&&(k.now&cell(c,s.h[c]))) t++; return t>=2; }
static long nPlan=0,nExit=0,nLate[3]={0},nFree[3]={0},nFlip=0;
struct Side{ State q; bool inPlan; Plan p; int N; };
static int step(RB&g,Side&x,int c,const char*&err){ State&q=x.q; Plan&p=x.p; const int N=x.N; int H=g.H; int row=g.h[c]; g.put(c,1); if(g.four(c,row)){ err="WHITE WINS"; return -1; } if(g.n==7*H){ err="draw"; return -1; }
  int b=g.winning(0); if(b>=0){ g.put(b,0); return 1; }
  int reply=-1; auto follow=[&](){ if(g.h[c]>=H) err="cannot answer above"; else reply=c; };
  if(!x.inPlan){ Key k=keyOf(q); auto itr=REC.find(k); bool mir=false; if(itr==REC.end()){ itr=REC.find(keyOf(mirrored(q))); mir=true; } if(itr==REC.end()){ err="ONE8 state unknown"; return -1; }
    if(itr->second.leaf){ Cells bc=blackCells(q); if(!planOf(q,bc,p)){ err=doubleThreat(q,bc)?"ONE8 double threat but no win":"ONE8 no plan"; return -1; } x.inPlan=true; nPlan++; }
    else { int a=-1; bool ib=inBlock(q,c); if(q.f[c]==OPEN&&!ib) a=c; else if(ib){ int target=(q.h[c]==R+1)?(R+N+1):(R+N); if(row<target) follow(); else a=14+c; } else if(q.f[c]==SEALED){ if(row+1<H) follow(); else a=7+c; } else follow();
      if(err) return -1; if(a>=0){ const Rec&rc=itr->second; bool sym=keyOf(q)==keyOf(mirrored(q)); int la=mir?(a/7)*7+6-a%7:a; if(sym&&la%7>3){ la=(la/7)*7+6-la%7; mir=!mir; } int r=rc.r[la],m=rc.m[la]; if(r==0xEE){ err="ONE8 action not in the strategy"; return -1; } if(r==0xFF){ err="ONE8 strategy expected an immediate win"; return -1; } if(mir){ r=(r/7)*7+6-r%7; int m2=0; for(int d=0;d<7;d++) if(m>>d&1) m2|=1<<(6-d); m=m2; }
        if(a<7) drop(q,c,1); else if(a<14){ climb(q,c,T-1); q.f[c]=CLOSED; } else { climb(q,c,q.h[c]==R+1?R+5:R+4); nExit++; }
        int d=r%7; if(r<7) drop(q,d,0); else if(r<14){ q.f[d]=FLIPPED; nFlip++; }
        else if(r<21){ int e=g.h[d]-R; if(e<0||e>N||e%2){ err="ONE8 late entry in an unexpected row"; return -1; } if(e==0){ drop(q,d,0); nLate[0]++; } else if(e==N){ climb(q,d,R+3); drop(q,d,0); nLate[2]++; } else { q.X|=cell(d,R); q.h[d]++; q.mix[d]=1; nLate[1]++; } }
        else { int f=g.h[d]-R; if(f<1||f>N+1||f%2==0){ err="ONE8 free move in an unexpected row"; return -1; } if(f==1){ if(q.mix[d]){ err="ONE8 f=1 on mixed col"; return -1; } drop(q,d,0); nFree[0]++; } else if(f==N+1){ climb(q,d,R+4); drop(q,d,0); nFree[2]++; } else { q.B&=~cell(d,R); q.X|=cell(d,R)|cell(d,R+1); q.h[d]=R+2; q.mix[d]|=2; nFree[1]++; } }
        for(int e=0;e<7;e++) if(m>>e&1) q.f[e]=SEALED; reply=d; } } }
  if(x.inPlan&&reply<0&&!err){ bool need=false; if(p.opt==2&&c==p.m&&(p.both>>c&1)){ int ry=p.y>=R+4?p.y+N-4:p.y; if(row==ry-2) need=true; else follow(); } else if(row+1<H) follow(); else need=true;
    if(need){ if(!(p.both>>c&1)){ err="ONE8 plan: tempo from an unexpected column"; return -1; } unsigned rest=p.both&~(1u<<c); bool ok=false; for(int f=0;f<7&&!ok;f++) if((rest|p.bo)>>f&1){ Set Q=p.P|p.U[f],VQ=p.V; if(oddCol(q,c)){ Q|=cell(c,T-1); if(q.h[c]==T-1) VQ|=cell(c,T-1); } if(!flat(Q,p.C)&&!canUpperExtra(Q,p.tbW,p.C)&&tempo(rest&~(1u<<f),p.bo&~(1u<<f),Q,VQ,p.U,p.C,p.tbW,q)){ p.V=VQ; p.both=rest&~(1u<<f); p.bo&=~(1u<<f); p.P=Q; reply=f; ok=true; } } if(!ok){ err="ONE8 plan: no free move"; return -1; } } }
  if(err) return -1; if(reply<0){ err="ONE8 no reply"; return -1; } int rr=g.h[reply]; if(!g.put(reply,0)){ err="ONE8 reply column full"; return -1; } if(g.four(reply,rr)) return 1; if(g.n==7*H){ err="draw"; return -1; } return 0; }
static void load(const char*fn){ pos=0; LINES.clear(); seen.clear(); FILE*f=fopen(fn,"rb"); if(!f){puts("no file");exit(2);} fseek(f,0,SEEK_END); D.resize(ftell(f)); rewind(f); if(fread(D.data(),1,D.size(),f)!=D.size()) exit(2); fclose(f);
  if(rd()!='C'||rd()!='4'||rd()!='E'||rd()!='7') fail("header"); int cap[7]; for(int c=0;c<7;c++) cap[c]=rd(); T=rd(); int n0=rd(),so=rd(),fi=rd(); R=rd(); for(int c=0;c<7;c++) if(cap[c]!=T) fail("caps"); if(n0||so||fi!=T) fail("mode"); if(T%2||T>18||R%2||R<2||R+4>=T) fail("block");
  for(int c=0;c<7;c++) for(int r=0;r<T;r++) for(int k=0;k<4;k++){ int dc=k?1:0,dr=k==0?1:k==1?0:k==2?1:-1,ec=c+3*dc,er=r+3*dr; if(ec>6||er<0||er>=T) continue; Line l; l.s=0; l.vert=k==0; l.low=max(r,er)<R+4; l.upper=min(r,er)>=R; for(int i=0;i<4;i++) l.s|=cell(c+i*dc,r+i*dr); LINES.push_back(l); }
  State s; memset(&s,0,sizeof s); int n=rd(); string h; for(int i=0;i<n;i++){ int c=rd(); if(c>6) fail("history"); h+=char('0'+c); drop(s,c,i%2); if(realFour(s.B)||realFour(s.W)) fail("game over in history"); }
  for(int c=0;c<7;c++) for(int r=R;r<min(s.h[c],R+4);r++) if(((s.B&cell(c,r))!=0)!=((r-R)%2==((s.B&cell(c,R))?0:1))) fail("history does not follow the pattern of the block");
  int tr0=rd(),wm=rd(),b=rd(); if(tr0) fail("tower"); if(b!=255&&wm!=255) fail("both b and wm set"); if(b==255){ if(n%2==0) fail("White must be to move"); } else { if(n%2) fail("Black must be to move"); if(b>6||(s.h[b]>=R&&s.h[b]<=R+4)) fail("first move"); drop(s,b,0); }
  seen.reserve(1<<22); if(wm!=255&&wm>20) fail("White action"); ONLY=wm; visit(s,0); if(wm!=255&&nReply==0) fail("nothing claimed"); if(pos!=D.size()) fail("extra bytes");
}
}

struct Game{ RB g; E11::Side e; BC::Side x; bool el,one,one8; ONE::Side y; ONE8::Side y8; bool first; };
static long nOne8=0;
static long nOne=0,nBC=0; static int WMOVE=255;
// the position in the notation of the second strategy; there more columns may be sealed
static bool handOver(Game&G){ const BC::State&q=G.x.q;
  if(!ONE::REC.empty()){ ONE::State o; memset(&o,0,sizeof o); for(int c=0;c<7;c++){ o.h[c]=q.h[c]; o.f[c]=q.f[c]; o.mix[c]=q.mix[c]; for(int r=0;r<q.h[c]&&r<ONE::T;r++){ Set from=BC::cell(c,r),to=ONE::cell(c,r); if(q.B&from) o.B|=to; if(q.W&from) o.W|=to; if(q.X&from) o.X|=to; } }
    unsigned free=0; for(int c=0;c<7;c++) if(o.f[c]==ONE::OPEN) free|=1u<<c; for(unsigned m=0;m<128;m++) if((m&~free)==0){ ONE::State t=o; for(int c=0;c<7;c++) if(m>>c&1) t.f[c]=ONE::SEALED; if(ONE::REC.count(ONE::keyOf(t))||ONE::REC.count(ONE::keyOf(ONE::mirrored(t)))){ G.y.q=t; G.y.inPlan=false; G.y.p=ONE::Plan{}; G.y.N=G.x.N; G.one=true; G.one8=false; nOne++; return true; } } }
  if(!ONE8::REC.empty()){ ONE8::State o; memset(&o,0,sizeof o); for(int c=0;c<7;c++){ o.h[c]=q.h[c]; o.f[c]=q.f[c]; o.mix[c]=q.mix[c]?1:0; for(int r=0;r<q.h[c]&&r<ONE8::T;r++){ Set from=BC::cell(c,r),to=ONE8::cell(c,r); if(q.B&from) o.B|=to; if(q.W&from) o.W|=to; if(q.X&from) o.X|=to; } }
    unsigned free=0; for(int c=0;c<7;c++) if(o.f[c]==ONE8::OPEN) free|=1u<<c; for(unsigned m=0;m<128;m++) if((m&~free)==0){ ONE8::State t=o; for(int c=0;c<7;c++) if(m>>c&1) t.f[c]=ONE8::SEALED; if(ONE8::REC.count(ONE8::keyOf(t))||ONE8::REC.count(ONE8::keyOf(ONE8::mirrored(t)))){ G.y8.q=t; G.y8.inPlan=false; G.y8.p=ONE8::Plan{}; G.y8.N=G.x.N; G.one=false; G.one8=true; nOne++; nOne8++; return true; } } }
  return false; }
// a position of the block model given in letters, with the sealed columns that the strategy knows
static bool toBC(const string&z,BC::Side&x){ BC::State o; if(!BC::read(z,o)) return false; unsigned free=0; for(int c=0;c<7;c++) if(o.f[c]==BC::OPEN) free|=1u<<c; for(unsigned m=0;m<128;m++) if((m&~free)==0){ BC::State t=o; for(int c=0;c<7;c++) if(m>>c&1) t.f[c]=BC::SEALED; if(BC::REC.count(BC::keyOf(t))||BC::REC.count(BC::keyOf(BC::mirrored(t)))){ x.q=t; x.inPlan=false; x.p=BC::Plan{}; x.N=4; return true; } } return false; }
// White plays column c, Black answers by the strategy.  1: Black has won, 0: the game goes on, -1: the strategy failed
static int step(Game&G,int c,const char*&err){ G.first=false; if(G.el){ int r=E11::step(G.g,G.e,c,err); if(r||E11::HAND.empty()) return r; G.el=false; if(G.g.H==14){ if(!BC::read(E11::HAND,G.x.q)){ err="notation"; return -1; } G.x.N=4; if(!handOver(G)){ err="position with one free centre cell is not in the list"; return -1; } } else { if(!toBC(E11::HAND,G.x)){ err="position with 13 centre stones is not in the list"; return -1; } nBC++; } return 0; } if(G.one) return ONE::step(G.g,G.y,c,err); if(G.one8) return ONE8::step(G.g,G.y8,c,err); long before=BC::nPair; int r=BC::step(G.g,G.x,c,err); if(r==0&&BC::nPair!=before&&G.g.h[3]==G.g.H-1){ if(!handOver(G)){ err="position with one free centre cell is not in the list"; return -1; } } return r; }
// set of positions already shown to be won (128-bit fingerprints of the position or its mirror image)
struct Fp{ uint64_t a,b; }; static vector<Fp> TAB; static uint64_t MASK=0,CNT=0,LIM=0,WON=0,DEEP=0; static uint64_t ZA[7][48][2],ZB[7][48][2];
static Fp fpOf(const RB&g){ Fp x{0,0},y{0,0}; for(int c=0;c<7;c++) for(int r=0;r<g.h[c];r++){ int v=g.g[c][r]-1; x.a^=ZA[c][r][v]; x.b^=ZB[c][r][v]; y.a^=ZA[6-c][r][v]; y.b^=ZB[6-c][r][v]; } if(y.a<x.a||(y.a==x.a&&y.b<x.b)) x=y; if(!x.a&&!x.b) x.a=1; return x; }
static bool fresh(const Fp&x){ uint64_t i=x.a&MASK; while(TAB[i].a||TAB[i].b){ if(TAB[i].a==x.a&&TAB[i].b==x.b) return false; i=(i+1)&MASK; } TAB[i]=x; CNT++; return true; }
static string PATH; static long BAD=0; static mt19937_64 RNG(1); static bool CUT=false;
static void all(const Game&x){ if(CNT>=LIM){ CUT=true; return; } int ord[7]={0,1,2,3,4,5,6}; for(int i=6;i>0;i--) swap(ord[i],ord[RNG()%(i+1)]); bool any=false;
  for(int i=0;i<7;i++){ int c=ord[i]; if(x.g.h[c]>=x.g.H) continue; if(x.first&&WMOVE!=255&&c!=WMOVE%7) continue; any=true; Game y=x; const char*err=0; int r=step(y,c,err); PATH+=char('0'+c); if(r<0){ if(++BAD<=5) printf("  FAILURE: %s after White's moves %s\n",err,PATH.c_str()); } else if(r==1) WON++; else { if((uint64_t)y.g.n>DEEP) DEEP=y.g.n; if(fresh(fpOf(y.g))) all(y); } PATH.pop_back(); if(BAD>5||CUT) return; }
  if(!any){ BAD++; printf("  FAILURE: board full after %s\n",PATH.c_str()); } }
static bool MAIN11=false;
static void start(Game&G,int n,int H){ G.g.init(H); G.e.q=E11::S0; G.e.inPlan=false; G.e.p=E11::Plan{}; G.x.q=BC::S0; G.x.inPlan=false; G.x.p=BC::Plan{}; G.x.N=4+n-13; G.el=MAIN11; G.one=false; G.one8=false; G.first=true; for(int r=0;r<n;r++) G.g.put(3,r%2); }
template<class F> static void files(const char*a,F load){ string l=a; if(l=="-") return; size_t p=0; while(p<l.size()){ size_t q=l.find(',',p); if(q==string::npos) q=l.size(); load(l.substr(p,q-p).c_str()); p=q+1; } }
int main(int ac,char**av){ if(ac<8){puts("ref13 MAIN.c4e bc.c4e,.. one.c4e,.. random GAMES SEED n:H..  |  ref13 MAIN.c4e bc.c4e,.. one.c4e,.. all LOG2TABLE MAXPOSITIONS SEED n:H..");return 2;} { FILE*f=fopen(av[1],"rb"); char m[5]={0}; if(!f||fread(m,1,4,f)!=4) return 2; fclose(f); MAIN11=string(m)=="C4EF"; } if(MAIN11) E11::load(av[1]); else BC::load(av[1]); files(av[2],[&](const char*f){ if(string(f)!=av[1]) BC::load(f); }); files(av[3],[&](const char*fn){ FILE*f=fopen(fn,"rb"); char m[5]={0}; if(!f||fread(m,1,4,f)!=4){ printf("no file %s\n",fn); exit(2); } fclose(f); if(string(m)=="C4E7") ONE8::load(fn); else ONE::load(fn); }); WMOVE=MAIN11?E11::WM0:BC::WM0; for(int i=3;i+1<ac;i++) av[i]=av[i+1]; ac--;
  bool ex=string(av[3])=="all"; uint64_t seed=strtoull(av[ex?6:5],0,10); printf("%zu (E11) + %zu (BC) + %zu (ONE6) + %zu (ONE7) states loaded\n",E11::REC.size(),BC::REC.size(),ONE::REC.size(),ONE8::REC.size()); bool allok=true; mt19937_64 z(20261225); for(auto&a:ZA) for(auto&b:a) for(auto&c:b) c=z(); for(auto&a:ZB) for(auto&b:a) for(auto&c:b) c=z(); if(ex){ int lg=atoi(av[4]); MASK=((uint64_t)1<<lg)-1; LIM=min<uint64_t>((uint64_t)strtod(av[5],0),MASK/10*9); }
  for(int hi=ex?7:6;hi<ac;hi++){ int kk=0,H=0; if(sscanf(av[hi],"%d:%d",&kk,&H)!=2||(MAIN11?kk!=11||H<14:kk<13||kk%2==0||H<kk+3)||H%2||H>46){ puts("n:H ?"); continue; } RNG.seed(seed*1000003+H*100+kk); BC::nPlan=BC::nExit=BC::nFlip=BC::nPair=0; E11::nPlan=E11::nPairs=E11::nFlip=0; ONE::nPlan=0; ONE8::nPlan=0; nOne=nOne8=nBC=0; Game s0; start(s0,kk,H);
    if(!ex){ long games=atol(av[4]),won=0,bad=0,maxn=0; double sumn=0; for(long it=0;it<games;it++){ Game x=s0; int style=RNG()%5,fav=RNG()%7; string log; const char*err=0; while(true){ int c; if(x.first&&WMOVE!=255) c=WMOVE%7; else if(style==4&&x.g.h[3]<H&&RNG()%3==0&&x.g.winning(1)<0){ c=3; x.g.put(3,1); bool lose=x.g.winning(0)>=0; x.g.n--; x.g.h[3]--; x.g.g[3][x.g.h[3]]=0; if(lose) c=whiteMove(x.g,0,RNG,fav); } else c=whiteMove(x.g,style==4?1:style,RNG,fav); if(c<0){ err="board full"; break; } log+=char('0'+c); int r=step(x,c,err); if(r) break; } if(err){ if(++bad<=3) printf("  FAILURE H=%d: %s after White's moves %s\n",H,err,log.c_str()); } else won++; maxn=max(maxn,(long)x.g.n); sumn+=x.g.n; }
      printf("centre %d, H=%d: %ld games, Black won %ld, failures %ld | longest game %ld stones, average %.1f | centre pairs %ld, games that reached one free centre cell %ld (C4E7: %ld), plans %ld, steps out of the block %ld, flips %ld\n",kk,H,games,won,bad,maxn,sumn/games,BC::nPair+E11::nPairs,nOne,nOne8,BC::nPlan+ONE::nPlan+ONE8::nPlan+E11::nPlan,BC::nExit,BC::nFlip); if(bad) allok=false; fflush(stdout); continue; }
    TAB.assign(MASK+1,Fp{0,0}); CNT=WON=DEEP=0; BAD=0; CUT=false; PATH.clear(); all(s0);
    printf("centre %d, H=%d: %s | %llu different positions with White to move, %llu wins played out, failures %ld, longest %llu stones | centre pairs %ld, one free centre cell %ld\n",kk,H,BAD?"FAILED":CUT?"no failure, but cut off at the limit":"COMPLETE: Black wins against every White play",(unsigned long long)CNT,(unsigned long long)WON,BAD,(unsigned long long)DEEP,BC::nPair+E11::nPairs,nOne); fflush(stdout); if(BAD) allok=false; }
  return allok?0:1; }
