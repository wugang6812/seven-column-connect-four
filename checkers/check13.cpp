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
  uint8_t tag=only==255?rd():'N';
  if(tag=='L'){ nLeaf++; if(thr>=2){nDouble++;return;} if(!plan(s,bc)) fail("leaf not justified"); nStatic++; return; }
  if(tag!='N') fail("bad tag"); nNode++; State ms=mirrored(s); bool sym=keyOf(s)==keyOf(ms); int acts=0; vector<State> next;
  for(int a=0;a<14;a++){ int c=a%7; State t=s; int fresh=-1; bool legal;
    if(a<7) legal=!sealedCol(s,c); else if(tracked(s,c)) legal=s.f[3]!=CLOSED&&s.f[3]!=FLIPPED&&s.r>=1&&s.r<=4; else legal=sealedCol(s,c)&&live(s,c)&&s.h[c]%2==1&&poison(s,bc,c)==99&&!(HX&&s.h[c]>=HX);
    if(!legal) continue; acts++; if(only!=255){ if(a!=(only==10?10:only)) continue; } else if(sym&&c>3) continue;
    if(a<7){ drop(t,c,1); if(!HX&&!SOFT&&t.h[c]==cap_[c]&&!tracked(t,c)) fresh=c; }
    else if(tracked(s,c)){ if(s.r==1){t.r=5;t.f[3]=CLOSED;} else if(s.r==2){t.r=1;t.we=1;} else t.r=2; }
    else { t.f[c]=CLOSED; if(FILL) for(int r=s.h[c];r<FILL;r++) drop(t,c,(r-s.h[c])%2?0:1); } // White used the column up; Black answered every other time
    bool open[7]; Set b2=blackCells(t); bool imm=false; for(int d=0;d<7;d++){ open[d]=t.f[d]==OPEN&&!(tracked(t,d))&&(t.h[d]<cap_[d]||d==fresh); if(open[d]&&(b2&cell(d,t.h[d]))) imm=true; }
    if(imm){nImm++;continue;}
    int r=rd(),m=rd(); nReply++;
    if(r==250){ string z; if(a!=3||m!=0||!inBlockModel(s,z)) fail("centre pair does not fit"); owed.push_back(z); nPair++; continue; }
    if(r<7){ if(!open[r]) fail("reply in a column that is not open"); drop(t,r,0); }
    else if(r==10&&tracked(t,3)){ if(t.f[3]==CLOSED||t.f[3]==FLIPPED||t.r<1||t.r>4) fail("centre is finished"); if(TOWER==4&&t.r==2&&a!=10) fail("late answer in the centre"); /* r=2 means "an even number of cells" here. Answered at once, White's centre stone changes nothing but the number of cells: the position is the one before it with two cells fewer, which is this claim again (induction on the number of cells) or, with one cell left, the state r=1 that is checked next. A later answer would not lead back to a position that has been checked for every number of cells. */ if(t.r==1){t.r=5;t.f[3]=CLOSED;} else if(t.r==2) t.r=1; else if(t.r==3) t.r=2; else {t.r=5;t.f[3]=FLIPPED;} nTempo++; }
    else if(r<14){ int d=r-7; if(open[d]||!live(t,d)||t.h[d]%2==0||!sealedCol(t,d)||(HX&&t.h[d]>=HX)) fail("illegal tempo move"); t.f[d]=FLIPPED; nTempo++; }
    else fail("bad reply code");
    for(int d=0;d<7;d++) if(m>>d&1){ if(t.f[d]!=OPEN) fail("sealing a column twice"); t.f[d]=SEALED; }
    next.push_back(t); }
  if(!acts) fail("white is never forced to lose here");
  for(const State&t:next) visit(t,depth+1); }
// lists: a claim with more sealed columns (Black only answers there) covers the same position with fewer; mirror images count as equal
typedef unordered_map<string,vector<uint8_t>> Table;
static bool split(const string&z,string col[7],unsigned&seal){ if(z.empty()||z[0]!='@') return false; int c=0; seal=0; for(int i=0;i<7;i++) col[i].clear(); for(size_t i=1;i<z.size();i++){ if(z[i]==','){ if(++c>6) return false; } else if(z[i]=='*') seal|=1u<<c; else col[c]+=z[i]; } return c==6; }
static string norm(const string col[7],unsigned&seal){ string a,b; unsigned r=0; for(int c=0;c<7;c++){ a+=col[c]+","; b+=col[6-c]+","; if(seal>>c&1) r|=1u<<(6-c); } if(b<a){ seal=r; return b; } return a; }
static void readList(const char*fn,Table&t,uint64_t&n){ FILE*g=fopen(fn,"r"); if(!g) fail("list file"); static char buf[4096]; while(fscanf(g,"%4095s",buf)==1){ string col[7]; unsigned se; if(!split(buf,col,se)) fail("list entry"); se&=~8u; if(col[3]!="bwbwbwbwbwbwb") continue; string k=norm(col,se); auto&v=t[k]; bool old=false; for(uint8_t x:v) if(x==se) old=true; if(!old) v.push_back(se); n++; } fclose(g); }
static bool has(const Table&t,const string&z){ string col[7]; unsigned se; if(!split(z,col,se)) return false; string k=norm(col,se); auto it=t.find(k); if(it==t.end()) return false; unsigned r=0; bool sym=true; for(int c=0;c<7;c++){ if(col[c]!=col[6-c]) sym=false; if(se>>c&1) r|=1u<<(6-c); } for(uint8_t x:it->second) if((se&~x)==0||(sym&&(r&~x)==0)) return true; return false; }
int main(int ac,char**av){ if(ac<2){puts("check13 file.c4e A=LIST .. B=LIST ..");return 2;} FILE*f=fopen(av[1],"rb"); if(!f){puts("no file");return 2;} fseek(f,0,SEEK_END); D.resize(ftell(f)); rewind(f); if(fread(D.data(),1,D.size(),f)!=D.size()) return 2; fclose(f);
  if(rd()!='C'||rd()!='4'||rd()!='E') fail("header"); int ver=rd(); if(ver!='F') fail("header"); ver='3'; int mc=0; for(int c=0;c<7;c++) cap_[c]=rd(); HX=rd(); N0=rd(); SOFT=rd(); if(ver=='3') FILL=rd(); if(HX){ if(HX>ROWS) fail("height too large"); BOARD=HX; }
  for(int c=0;c<7;c++){ if(N0&&c==3){ if(cap_[3]!=N0||N0%2==0) fail("centre height"); continue; } if(cap_[c]%2) fail("caps must be even"); if(!HX&&cap_[c]>12) fail("cap too large"); /* an uncovered White cell lies at row <= cap (or in the tracked centre, where everything repeats every two rows), so 17 rows show every harmful line */ mc=max(mc,cap_[c]); }
  if(N0&&(N0>13||mc>10)) fail("cap or centre height too large"); /* tracked centre needs max_h+5 <= 16 < ROWS and N0+2 < ROWS */
  LOW=HX?HX:SOFT?SOFT:mc+2; if(SOFT&&(SOFT%2||mc>SOFT)) fail("caps above the lowest height"); if(FILL&&(FILL%2||FILL>LOW||FILL<mc)) fail("fill height"); if(!HX&&FILL>14) fail("fill height too large");
  for(int c=0;c<7;c++) for(int r=0;r<BOARD;r++) for(int k=0;k<4;k++){ int dc=k?1:0,dr=k==0?1:k==1?0:k==2?1:-1,ec=c+3*dc,er=r+3*dr; if(ec>6||er<0||er>=BOARD) continue; Line l; l.s=0; l.vert=k==0; for(int i=0;i<4;i++) l.s|=cell(c+i*dc,r+i*dr); LINES.push_back(l); }
  State s; memset(&s,0,sizeof s); int n=rd(); string h; for(int i=0;i<n;i++){ int c=rd(); if(c>6) fail("history"); h+=char('0'+c); drop(s,c,i%2); if(realFour(s.B)||realFour(s.W)) fail("game over in history"); } int tr0=rd(),wm=ver=='3'?rd():255,b=rd();
  if(b!=255&&wm!=255) fail("both b and wm set");
  if(N0&&s.h[3]>N0) fail("history too high in the centre"); if(tr0){ if(!N0||s.h[3]!=N0||tr0>4) fail("tower state"); s.r=tr0; TOWER=tr0; if(tr0!=1&&tr0!=4) fail("tower state"); } if(N0&&!tr0) fail("tower state"); int FROM=LOW; if(N0) FROM=max(LOW,N0+(tr0==1?1:3)); if(N0&&HX) fail("tower with known height"); /* the claim starts at height FROM; Black cells are still only used below row LOW */
  if(b==255){ if(n%2==0) fail("White must be to move"); } else { if(n%2) fail("Black must be to move"); if(b>6||s.h[b]>=cap_[b]) fail("first move"); drop(s,b,0); }
  seen.reserve(1<<22); if(wm!=255&&wm>13) fail("White action"); ONLY=wm; if(wm!=255) nReply=0; visit(s,0); if(wm!=255&&nReply==0) fail("nothing claimed"); if(pos!=D.size()) fail("extra bytes"); if(HX||N0||SOFT||FILL!=12) fail("mode"); for(int c=0;c<7;c++) if(cap_[c]!=12) fail("mode");
  Table A,B; uint64_t nA=0,nB=0; for(int i=2;i<ac;i++){ if(!strncmp(av[i],"A=",2)) readList(av[i]+2,A,nA); else if(!strncmp(av[i],"B=",2)) readList(av[i]+2,B,nB); else fail("argument"); } sort(owed.begin(),owed.end()); owed.erase(unique(owed.begin(),owed.end()),owed.end()); uint64_t missA=0,missB=0; FILE*og=getenv("OWED")?fopen(getenv("OWED"),"w"):0; for(auto&z:owed){ if(!has(A,z)){ missA++; if(og) fprintf(og,"A %s\n",z.c_str()); } if(!has(B,z)){ missB++; if(og) fprintf(og,"B %s\n",z.c_str()); } } if(og) fclose(og);
  if(missA||missB){ printf("INCOMPLETE %s after White plays %d: states %llu, centre pairs %llu, positions owed %zu, not in the lists A %llu, not in the lists B %llu\n",h.c_str(),wm,(unsigned long long)seen.size(),(unsigned long long)nPair,owed.size(),(unsigned long long)missA,(unsigned long long)missB); return 1; }
  char tw[200]=""; if(tr0==1) sprintf(tw,", centre tower of any odd height n >= %d with one cell left (H = n+1)",N0); else if(tr0) sprintf(tw,", centre tower of any odd height n >= %d with H-n >= 3 cells left",N0);
  printf("VERIFIED %s%s%s : Black wins on 7 x H for %s%d%s | states %llu (nodes %llu, leaves %llu = %llu plans + %llu double threats), replies %llu (%llu tempo), immediate wins %llu, tallest exact column %d, centre pairs %llu (%zu positions, all in the lists A of %llu and B of %llu), depth %d\n",h.c_str(),b==255?(wm==255?"":" after White plays "):" -> B",b==255?(wm==255?"":to_string(wm==10?3:wm).c_str()):to_string(b).c_str(),HX?"H = ":"every even H >= ",FROM,tw,(unsigned long long)seen.size(),(unsigned long long)nNode,(unsigned long long)nLeaf,(unsigned long long)nStatic,(unsigned long long)nDouble,(unsigned long long)nReply,(unsigned long long)nTempo,(unsigned long long)nImm,maxH,(unsigned long long)nPair,owed.size(),(unsigned long long)nA,(unsigned long long)nB,maxDepth); return 0; }
