/* A fixed beginning plus K more black squares, added in every way; then each board walks on until it is dropped.
   Sixteen ants walk together (AVX-512) on boards of 128 x 128 bits. Written by Claude.

   Langton's ant starts at (0,0) facing north. White: turn right. Black: turn left. Flip the square, move one step.
   Each new square is a white square at the moment the ant reads it for the first time, at most H steps after the one before and at step TMAX at the latest.
   A wait ends early if 312 turns in a row were the same as the turns 104 steps earlier, all within this wait, or if the ant leaves the box -46 <= x, y <= 45.
   A wait of up to NEAR steps is short, a longer one (up to H) is long, and only LONG of the K waits may be long. (With LONG = K this changes nothing.)
   After the last square a piece of straight wall (32 turns equal to the 32 before them, looked at every 16 steps) must appear every GAP steps or so.
   A board that lasts LAST steps after its last square is printed as "8 casas : x,y x,y ...", that is, "8 squares".

   gcc -O3 -march=native complete16.c -o complete16
   ./complete16 "x,y x,y ..." K H NEAR LONG TMAX GAP LAST PART PARTS
   The search for eight squares: for each of the thirteen beginnings and for PART = 0 ... 1023
   ./complete16 "-2,1 3,4 4,4 5,5" 4 2100 100 4 5100 1700 16000 PART 1024
   The last line says how many boards ("chaos") were tested and how many got to LAST ("passaram"). */
#include <stdio.h>
#include <stdlib.h>
#include <string.h>
#include <stdint.h>
#include <immintrin.h>
typedef uint64_t u64;typedef uint32_t u32;
#define LW 7
#define W 128
#define NW 512
static const int D[4]={W,1,-W,-1};
static u32 B[16*NW] __attribute__((aligned(64)));static u32 cor[NW] __attribute__((aligned(64))),vis[NW] __attribute__((aligned(64)));
static u32 Lp[16] __attribute__((aligned(64))),Ld[16] __attribute__((aligned(64))),Lh[16] __attribute__((aligned(64))),H1[16] __attribute__((aligned(64))),H2[16] __attribute__((aligned(64))),ULT[16] __attribute__((aligned(64))),INI[16] __attribute__((aligned(64)));
static u32 livre=0xffff;static u32 rel=1000;static int Lini[16][16],Lni[16];
static int H,GAP,FIM,parte,partes,nn,ini[16],ni;static u64 finais,sobre,conta1,blocos,ocup;
static void escreve(int i){sobre++;printf("%d casas :",Lni[i]);for(int k=0;k<Lni[i];k++)printf(" %d,%d",(Lini[i][k]&(W-1))-W/2,(Lini[i][k]>>LW)-W/2);puts("");fflush(stdout);}
static void bloco(void){ // 16 steps for all sixteen ants
 const __m512i base=_mm512_setr_epi32(0,512,1024,1536,2048,2560,3072,3584,4096,4608,5120,5632,6144,6656,7168,7680),um=_mm512_set1_epi32(1),tres=_mm512_set1_epi32(3),c31=_mm512_set1_epi32(31);
 const __m512i T=_mm512_setr_epi32(W,1,-W,-1,W,1,-W,-1,W,1,-W,-1,W,1,-W,-1);
 __m512i p=_mm512_load_si512(Lp),d=_mm512_load_si512(Ld),h=_mm512_load_si512(Lh);__mmask16 viva=(__mmask16)~livre;
 for(int s=0;s<16;s++){
  __m512i ix=_mm512_add_epi32(base,_mm512_srli_epi32(p,5));__m512i w=_mm512_mask_i32gather_epi32(um,viva,ix,B,4);
  __m512i bit=_mm512_sllv_epi32(um,_mm512_and_si512(p,c31));__mmask16 k=_mm512_test_epi32_mask(w,bit);
  _mm512_mask_i32scatter_epi32(B,viva,ix,_mm512_xor_si512(w,bit),4);
  d=_mm512_and_si512(_mm512_mask_add_epi32(_mm512_add_epi32(d,um),k,d,tres),tres);
  h=_mm512_add_epi32(h,h);h=_mm512_mask_or_epi32(h,k,h,um);
  p=_mm512_add_epi32(p,_mm512_permutexvar_epi32(d,T));}
 rel++;blocos++;ocup+=__builtin_popcount(viva);
 __m512i h2=_mm512_load_si512(H2);__mmask16 muro=_mm512_cmpeq_epi32_mask(h,h2);
 _mm512_store_si512(H2,_mm512_load_si512(H1));_mm512_store_si512(H1,h);
 __m512i R=_mm512_set1_epi32(rel);__m512i u=_mm512_mask_mov_epi32(_mm512_load_si512(ULT),muro,R);_mm512_store_si512(ULT,u);
 __mmask16 tarde=_mm512_cmpgt_epu32_mask(_mm512_sub_epi32(R,u),_mm512_set1_epi32(GAP/16));
 __m512i x=_mm512_sub_epi32(_mm512_and_si512(p,_mm512_set1_epi32(W-1)),_mm512_set1_epi32(17)),y=_mm512_sub_epi32(_mm512_srli_epi32(p,LW),_mm512_set1_epi32(17));
 __mmask16 fora=_mm512_cmpge_epu32_mask(x,_mm512_set1_epi32(W-34))|_mm512_cmpge_epu32_mask(y,_mm512_set1_epi32(W-34));
 __mmask16 fim=_mm512_cmpge_epu32_mask(_mm512_sub_epi32(R,_mm512_load_si512(INI)),_mm512_set1_epi32(FIM/16));
 _mm512_store_si512(Lp,p);_mm512_store_si512(Ld,d);_mm512_store_si512(Lh,h);
 u32 morta=(tarde|fora)&viva,ganha=fim&viva&~morta;for(u32 g=ganha;g;g&=g-1)escreve(__builtin_ctz(g));livre|=morta|ganha;
}
static void decide(int p,int d,u32 h){finais++;while(!livre)bloco();int i=__builtin_ctz(livre);livre&=livre-1;memcpy(B+i*NW,cor,sizeof cor);Lp[i]=p;Ld[i]=d;Lh[i]=h;H1[i]=H2[i]=0xffffffffu;ULT[i]=INI[i]=rel;memcpy(Lini[i],ini,sizeof ini);Lni[i]=ni;}
static inline int borda(int p){int x=p&(W-1);return x<18||x>W-19||p<18*W||p>=(W-18)*W;}
static int PERTO,MAXL,TMAX;
static void nivel(int falta,int p,int d,u32 h,long T,int lon){static int logs[10][20000];int*L=logs[falta];int n=0;static uint8_t hh[10][104];uint8_t*q=hh[falta];memset(q,2,104);int i=0,run=0;
 int lim=lon<MAXL?H:PERTO; // once the long waits are used up, only short ones are allowed
 for(int t=0;t<lim&&T+t<=TMAX;t++){u32 k=1u<<(p&31);u32*c=cor+(p>>5),*v=vis+(p>>5);int novo=!(*v&k);
  if(novo&&!(*c&k)){int faz=1;if(partes>1&&ni==nn)faz=(conta1++%partes)==(u64)parte;
   if(faz){*v|=k;ini[ni++]=p;int d2=(d+3)&3;u32 h2=h<<1|1;if(falta==1)decide(p+D[d2],d2,h2);else nivel(falta-1,p+D[d2],d2,h2,T+t+1,lon+(t>=PERTO));ni--;*v&=~k;}}
  int b=(*c&k)!=0;L[n++]=p<<1|novo;*c^=k;*v|=k;h=h<<1|b;if(q[i]==b)run++;else run=0;q[i]=b;if(++i==104)i=0;d=(d+1+2*b)&3;p+=D[d];
  if(run>=312||borda(p))break;}
 while(n-->0){int r=L[n]>>1;cor[r>>5]^=1u<<(r&31);if(L[n]&1)vis[r>>5]&=~(1u<<(r&31));}
}
int main(int c,char**v){int k=atoi(v[2]);H=atoi(v[3]);PERTO=atoi(v[4]);MAXL=atoi(v[5]);TMAX=atoi(v[6]);GAP=atoi(v[7]);FIM=atoi(v[8]);parte=atoi(v[9]);partes=atoi(v[10]);char*q=v[1];int x,y,e,n=0,nuc[32];
 for(int i=0;i<16;i++)Lp[i]=(W/2)*W+W/2;
 while(sscanf(q," %d,%d%n",&x,&y,&e)==2){int p=(y+W/2)*W+x+W/2;cor[p>>5]|=1u<<(p&31);nuc[n++]=p;q+=e;}
 int p=(W/2)*W+W/2,d=0,falta=n;long t=0;u32 h=0;
 while(falta&&t<20000){if(!(vis[p>>5]>>(p&31)&1))for(int i=0;i<n;i++)if(nuc[i]==p){falta--;ini[ni++]=p;}int b=cor[p>>5]>>(p&31)&1;cor[p>>5]^=1u<<(p&31);vis[p>>5]|=1u<<(p&31);h=h<<1|b;d=(d+1+2*b)&3;p+=D[d];t++;if(borda(p))break;}
 if(falta){printf("nucleo nao foi todo pisado\n");return 1;}nn=ni;
 nivel(k,p,d,h,t,0);while((livre&0xffff)!=0xffff)bloco();
 fprintf(stderr,"nucleo [%s] ultima no passo %ld, +%d H%d PERTO%d LONGAS%d TMAX%d GAP%d FIM%d parte %d/%d: %llu chaos, %llu passaram; ocupacao %.2f; %llu milhoes de passos\n",v[1],t,k,H,PERTO,MAXL,TMAX,GAP,FIM,parte,partes,(unsigned long long)finais,(unsigned long long)sobre,(double)ocup/16/(blocos?blocos:1),(unsigned long long)ocup*16/1000000);}
