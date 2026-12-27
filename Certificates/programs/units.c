/* units.c : the units of the search (states, steps, finished maps, cuts) in compact form, and back.

   units e case.dat in.raw out.bin      the records of the modules -> compact form
   units d case.dat in.bin out.dec      compact form -> the texts of the modules (deflate + base64) and the references of the units

   A group of the kind 1 (classes of degree 4 to 7, 31 points) gives instead the texts of the paths side by side, lanes.h.

   Everything that follows from the steps is computed again: the states, the faces, the prices of the closed stars, the largest value of every
   face in a cut, the envelope of the lines. What remains is written with an adaptive arithmetic code whose contexts come from the state of the search.
   The two directions use the same functions; `dec` tells the direction. Only integers are used, so every compiler gives the same result. */
typedef unsigned char u8; typedef unsigned short u16; typedef unsigned int u32; typedef unsigned long long u64; typedef long long ll; typedef __int128 LL; typedef unsigned __int128 UU;
#ifdef NOLIBC
typedef struct FILE_ FILE; typedef __SIZE_TYPE__ size_t; FILE*fopen(const char*,const char*); size_t fread(void*,size_t,size_t,FILE*); size_t fwrite(const void*,size_t,size_t,FILE*); int fclose(FILE*); int fseek(FILE*,long,int); long ftell(FILE*);
int printf(const char*,...); void*malloc(size_t); void*calloc(size_t,size_t); void*realloc(void*,size_t); void free(void*); void exit(int); void*memcpy(void*,const void*,size_t); void*memset(void*,int,size_t); int memcmp(const void*,const void*,size_t); int sprintf(char*,const char*,...);
#define SEEK_END 2
#define SEEK_SET 0
#else
#include <stdio.h>
#include <stdlib.h>
#include <string.h>
#endif
int rawdeflate(const unsigned char*in,unsigned long n,unsigned char*out,unsigned long cap,unsigned long*m,int memlevel); /* zpack.c */
static void die(const char*s){ printf("ERROR %s\n",s); exit(1); }
#define NEED(c,s) do{ if(!(c))die(s); }while(0)
static int N,dec;

/* ---------- the arithmetic code: every binary decision is predicted by several adaptive counters, mixed by weights that are learned ---------- */
#define HB 22
static u32*H; static int str_[4096]; static int rec_[1024]; static u8*io; static size_t ip,in_,iocap; static u32 x1=0,x2=0xffffffff,xx; static double cost_[64]; static int id_; static ll nb_[64];
static int squash(int d){ static const int t[33]={1,2,3,6,10,16,27,45,73,120,194,310,488,747,1101,1546,2047,2549,2994,3348,3607,3785,3901,3975,4022,4050,4068,4079,4085,4089,4092,4093,4094}; if(d>2047)return 4095; if(d<-2047)return 0; int w=d&127; d=(d>>7)+16; return (t[d]*(128-w)+t[d+1]*w+64)>>7; }
static void coder(void){ H=malloc(sizeof(u32)<<HB); int pi=0; for(int x=-2047;x<=2047;x++){int v=squash(x);for(int i=pi;i<=v;i++)str_[i]=x;pi=v+1;} for(int i=pi;i<4096;i++)str_[i]=2047; for(int i=0;i<1024;i++)rec_[i]=65536/(i+1.6)/1; }
static void coder0(void){ for(u32 i=0;i<1u<<HB;i++)H[i]=1u<<31; }
static void put8(int c){ if(ip>=iocap){iocap=iocap*2+(1<<20);io=realloc(io,iocap);} io[ip++]=c; }
static int code1(int y,int p){ /* p: probability of 1, 1..4095 */ u32 m=x1+(x2-x1>>12)*p; if(dec)y=xx<=m; if(y)x2=m;else x1=m+1; while(((x1^x2)&0xff000000)==0){ if(dec)xx=xx<<8|(ip<in_?io[ip]:0),ip++;else put8(x2>>24); x1<<=8;x2=x2<<8|255; } return y; }
static void flush1(void){ if(!dec)for(int i=0;i<4;i++){put8(x1>>24);x1<<=8;} }
#define MAXI 8
static int W_[1<<12][MAXI]; static int LIMIT=1000;
static u32 hsh(u32 a,u32 b){ u32 h=a*0x2c9277b5u+b*0x9e3779b1u; h^=h>>15; h*=0x85ebca6bu; h^=h>>13; return h; }
#ifdef STAT
#include <math.h>
#endif
/* one decision y with n contexts c (hashed already) and the set of weights m */
static int bit(int y,int m,int n,const u32*c){ u32*s[MAXI]; int st[MAXI]; ll dot=0; int*w=W_[m&4095]; for(int i=0;i<n;i++){ s[i]=&H[c[i]>>(32-HB)]; st[i]=str_[*s[i]>>20]; dot+=(ll)w[i]*st[i]; }
  int p=squash((int)(dot>>16)); if(p<1)p=1; if(p>4095)p=4095; y=code1(y,p);
#ifdef STAT
  cost_[id_]-=log2(y?p/4096.:1-p/4096.); nb_[id_]++;
#endif
  int err=((y<<12)-p)*10; for(int i=0;i<n;i++){ w[i]+=(st[i]*err+0x8000)>>16; u32 v=*s[i]; int k=v&1023; u32 q=v>>10; if(y)q+=(u32)(((u64)((1u<<22)-1-q)*rec_[k])>>16); else q-=(u32)(((u64)q*rec_[k])>>16); *s[i]=q<<10|(k<LIMIT?k+1:k); } return y; }
static void weights(void){ for(int i=0;i<1<<12;i++)for(int j=0;j<MAXI;j++)W_[i][j]=1<<14; }
static u64 raw(u64 v,int n){ u64 r=0; for(int i=n-1;i>=0;i--){int y=code1(v>>i&1,2048);r=r<<1|y;} 
#ifdef STAT
  cost_[id_]+=n;
#endif
  return r; }
/* a number of n bits by a binary tree under contexts */
static int tree(int v,int n,int m,int k,const u32*c){ u32 d[MAXI]; int r=1; for(int i=n-1;i>=0;i--){ for(int j=0;j<k;j++)d[j]=hsh(c[j],r+77777); r=r<<1|bit(v>>i&1,m,k,d); } return r-(1<<n); }
static int blen(u64 v){ int n=0; while(v){n++;v>>=1;} return n; }
/* any number: length, two leading bits, the rest; tz: the common number of zeros at the end is known */
static u64 unum(u64 v,int m,int k,const u32*c){ int l=tree(blen(v),6,m,k,c); if(l<2)return l; u32 d[MAXI]; int t=l-1<2?l-1:2; for(int j=0;j<k;j++)d[j]=hsh(c[j],1000+l); int hi=tree(v>>(l-1-t)&((1<<t)-1),t,m,k,d); int rest=l-1-t; u64 r=((u64)1<<t|hi)<<rest; return r|(rest?raw(v&(((u64)1<<rest)-1),rest):0); }
static ll snum(ll v,int m,int k,const u32*c){ u64 a=unum(v<0?-v:v,m,k,c); if(!a)return 0; u32 d[MAXI]; for(int j=0;j<k;j++)d[j]=hsh(c[j],500); return bit(v<0,m,k,d)?-(ll)a:(ll)a; }
static u32 cnum(u32 v,int id){ u32 c[1]={hsh(9999,id)}; return unum(v,4000,1,c); }

/* ---------- the states (the rules of Tammes/BigKernel.lean) ---------- */
typedef struct{ int a[4]; } V; typedef struct{ u8 l,v[33]; } Hole;
typedef struct{ u8 t[33][33],dg[33],lab[33],rm[33],mk[33],cu[33]; int n,q[8],nh; V b; Hole hs[14]; } St;
#define INF 1000000
typedef struct{ int id,T[8],rd,B[4]; u16*x[3]; } Cl; static Cl*cl; static int ncl; static V Y[3][8][16384],*W5[4][3][8]; static int RH,BB[4];
static ll J_[5]; /* o S q b of JOINT */ static int zt[9];
static V vmin(V x,V y){ for(int l=0;l<4;l++)if(y.a[l]<x.a[l])x.a[l]=y.a[l]; return x; }
static int over(const V*x){ for(int l=0;l<4;l++)if(x->a[l]>BB[l])return 1; return 0; }
static int pos_(const V*x){ for(int l=0;l<4;l++)if(x->a[l]>0)return 1; return 0; }
static void mkW(void){ V vi={{INF,INF,INF,INF}}; for(int st=0;st<4;st++)for(int t=0;t<3;t++)for(int h=4;h<8;h++){ int n5=1; for(int i=0;i<h;i++)n5*=5; V*w=W5[st][t][h]; if(!w)w=W5[st][t][h]=malloc(n5*sizeof(V));
  for(int z=n5-1;z>=0;z--){ int y=z,p=1,q=0,m=1,z0=-1; for(int i=0;i<h;i++,y/=5,p*=5,m*=4){int d=y%5;if(!d)z0=p;else q+=(d-1)*m;} if(z0<0)w[z]=Y[t][h][q]; else{ V b=vi; for(int d=1;d<5;d++)if((d!=1||(st&1))&&(d!=4||(st&2)))b=vmin(b,w[z+d*z0]); w[z]=b; } } } }
static void tables(const Cl*c){ const int*T=c->T; int rd=c->rd; for(int q=0;q<3;q++)BB[q+1]=c->B[q]; BB[0]=BB[1]; ll b=T[rd]; size_t p=0; RH=rd;
  for(int h=4;h<8;h++){ for(int z=0;z<1<<2*h;z++){ int k=0; for(int i=0;i<h;i++)k+=4+(z>>2*i&3)==rd; int ex=0; for(int q=0;q<3;q++)ex|=c->x[q][p+z]>BB[q+1]; ll x=c->x[0][p+z];
     for(int t=0;t<3;t++){ V v; for(int q=0;q<3;q++)v.a[q+1]=c->x[q][p+z]; ll y=t==0?(h==rd?b*x:INF):h==rd?0:t==1?(k?b*x/k:INF):k?0:x; v.a[0]=y>INF?INF:y; for(int l=0;l<4;l++)if(ex||(l?v.a[l]:y)>32767)v.a[l]=INF; Y[t][h][z]=v; } } p+=(size_t)1<<2*h; } mkW(); }
static void tables8(void){ for(int l=0;l<4;l++)BB[l]=32767; RH=7; memset(Y,0,sizeof Y); mkW(); }
static void face(St*S,int x,int y,int z){ S->t[x][y]=z;S->t[y][z]=x;S->t[z][x]=y; }
static void edge(St*S,int x){ S->dg[x]++;S->rm[x]--; }
static int occ(const St*S,int v){ int c=0; for(int i=0;i<S->nh;i++)for(int j=0;j<S->hs[i].l;j++)c+=S->hs[i].v[j]==v; return c; }
static int open1; /* the last arc was open */
static int arc(const St*S,int v,int*u){ u64 m1=0,m2=0; for(int x=1;x<=S->n;x++){int y=S->t[x][v];m1|=(u64)(y!=0)<<x;m2|=(u64)1<<y;} u64 f=m1&~m2; if(f&(f-1))return 0; open1=f!=0; int st=f?__builtin_ctzll(f):0,any=m1?63-__builtin_clzll(m1):0; *u=st?st:any; int k=1,x=*u; while(S->t[x][v]&&S->t[x][v]!=*u){x=S->t[x][v];k++;} return k; }
static V slack(const St*S,int v,int u,int*fin){ int x=u,h=S->lab[v],un=0,z=0; for(int i=0;i<h;i++){un+=!S->lab[x];z=z*5+(S->lab[x]?S->lab[x]-3:0);x=S->t[x][v];} *fin=!un; return W5[(S->q[4]>0)|(S->q[7]>0)<<1][v==1?0:v<=RH+1?1:2][h][z]; }
static int closev(St*S,int v){ if(S->lab[v])return S->rm[v]==0; int d=S->dg[v]; if(d<4||d>7||!S->q[d])return 0; S->lab[v]=d;S->q[d]--; return 1; }
static int opts(const St*S,int x,int*h){ int c=0; for(int k=S->dg[x]>4?S->dg[x]:4;k<8;k++)if(S->q[k]){c++;*h=k;} return c; }
static void setlab(St*S,int x,int h){ S->rm[x]=h-S->dg[x];S->lab[x]=h;S->q[h]--; }
static void drop(St*C,int h){ for(int i=h;i+1<C->nh;i++)C->hs[i]=C->hs[i+1]; C->nh--; }
static Hole*push(St*C){ NEED(C->nh<14,"holes"); for(int i=C->nh;i>0;i--)C->hs[i]=C->hs[i-1]; C->nh++; return &C->hs[0]; }
/* the child with the third vertex number j of the hole (j = 1: a new vertex); 0 if there is none */
static int child(const St*S,int h,int p,int j,St*C){ const Hole*B=&S->hs[h]; int L=B->l;
#define g(i) B->v[(p+(i))%L]
  int a=g(0),b=g(1),c; if(L==3){ if(j!=2)return 0; c=g(2); *C=*S; drop(C,h); face(C,a,b,c); int v[3]={a,b,c}; for(int i=0;i<3;i++){St*R=C;if(!occ(R,v[i])&&!closev(C,v[i]))return 0;} return 1; }
  int fa=!S->rm[a],fb=!S->rm[b]; if(fa&&fb)return 0; if(fa&&j!=L-1)return 0; if(fb&&j!=2)return 0;
  if(j==1){ if(S->n>=N)return 0; *C=*S; drop(C,h); c=++C->n; face(C,a,b,c);edge(C,a);edge(C,b);C->dg[c]=2;C->rm[c]=S->q[7]?5:4; Hole*o=push(C); o->l=L+1;o->v[0]=a;o->v[1]=c; for(int i=1;i<L;i++)o->v[i+1]=g(i); return 1; }
  c=g(j); if(j==2||j==L-1){ int x=j==2?a:b,y=j==2?b:a; if(S->rm[c]<1||(j==2?S->t[a][c]:S->t[c][b]))return 0; *C=*S; drop(C,h); face(C,a,b,c);edge(C,x);edge(C,c); if(!occ(C,y)&&!closev(C,y))return 0; Hole*o=push(C); o->l=L-1;o->v[0]=x; for(int i=2;i<L;i++)o->v[i-1]=g(i); return 1; }
  if(S->rm[c]<2||S->t[c][b]||S->t[a][c])return 0; *C=*S; drop(C,h); face(C,a,b,c);edge(C,a);edge(C,b);edge(C,c);edge(C,c); Hole*o=push(C); o->l=L-j+1;o->v[0]=a; for(int i=j;i<L;i++)o->v[i-j+1]=g(i); o=push(C); o->l=j;o->v[0]=b; for(int i=2;i<=j;i++)o->v[i-1]=g(i); return 1;
#undef g
}
typedef struct{ int v,u,r; V s; } Star;
/* the prices of the closed stars that are not counted yet; cu: the first neighbour of a closed star, it does not change any more */
static V stars(St*S,Star*P,int*np){ V s=S->b; int n=0; for(int v=1;v<=S->n;v++)if(!S->mk[v]&&S->lab[v]&&S->dg[v]==S->lab[v]){ int u=S->cu[v],f; if(!u){ int k=arc(S,v,&u); if(k<S->lab[v]||!S->t[u][v])continue; if(!open1)S->cu[v]=u; } V q=slack(S,v,u,&f); if(pos_(&q)){ P[n].v=v;P[n].u=u;P[n].s=q; int r=0; for(int l=0;l<4;l++){int e=(int)((ll)q.a[l]*4096/BB[l]);if(e>r)r=e;} P[n++].r=r; for(int l=0;l<4;l++)s.a[l]+=q.a[l]; } } *np=n; return s; }
typedef struct{ int e,h,p; } Cd;
static int cands(const St*S,Cd*e){ int n=0; for(int h=0;h<S->nh;h++)for(int p=0;p<S->hs[h].l;p++){ int L=S->hs[h].l,ra=S->rm[S->hs[h].v[p]],rb=S->rm[S->hs[h].v[(p+1)%L]]; int x=(ra<rb?ra:rb)*1000+(ra<rb?rb:ra)*100+L; if(L==3)x=-1;else if(!ra&&!rb)x=-2; int i=n++; while(i>0&&e[i-1].e>x){e[i]=e[i-1];i--;} e[i].e=x;e[i].h=h;e[i].p=p; } return n; }

/* ---------- bytes ---------- */
typedef struct{ u8*b; size_t n,cap; } Bf;
static void bp(Bf*b,const void*p,size_t n){ if(b->n+n>b->cap){b->cap=(b->n+n)*2+256;b->b=realloc(b->b,b->cap);} memcpy(b->b+b->n,p,n); b->n+=n; }
static void b1(Bf*b,int c){ u8 x=c; bp(b,&x,1); } static void le(Bf*b,u64 v,int n){ for(int i=0;i<n;i++)b1(b,v>>(8*i)&255); }
typedef struct{ u8 b[2048]; int n; } BV; /* a number */
static void vput(BV*x,int p,int n,UU v){ while(n>0){ int i=p>>3,o=p&7,m=8-o<n?8-o:n; NEED(i<2048,"number"); while(x->n<=i)x->b[x->n++]=0; x->b[i]|=(u8)((unsigned)(v&((1u<<m)-1))<<o); v>>=m;p+=m;n-=m; } NEED(!v,"field"); }
static UU vget(const u8*b,int len,int p,int n){ UU r=0; for(int i=0;i<n;){ int k=(p+i)>>3,o=(p+i)&7,m=8-o<n-i?8-o:n-i; UU c=k<len?(b[k]>>o)&((1u<<m)-1):0; r|=c<<i; i+=m; } return r; }
static void vout(Bf*o,BV*x,int trim){ if(trim)while(x->n&&!x->b[x->n-1])x->n--; le(o,x->n,2); bp(o,x->b,x->n); }
static void vnum(Bf*o,UU v){ BV x; x.n=0; vput(&x,0,128,v); vout(o,&x,1); }
#include "cuts.h"

/* ---------- the units ---------- */
typedef struct{ Bf st,t,h,c; int ns,nc,nf,nt; u8 prev[64]; /* reading: */ const u8*r; size_t q; const u8*hs; size_t hq,cq; } Un;
static struct{ Bf W,Z; int ns; Bf ref; }*done; static int ndone,cdone; static int per; static int rootno,kind8;
static struct{ const u8*W; size_t wn; const u8*Z; size_t zn; }*src; static int nsrc;
static void recW(Bf*s,const St*S,int k){ static u8 D[1184]; memset(D,0,sizeof D); D[0]=1;D[1024]=8*S->n;D[1088]=1; for(int h=4;h<8;h++)D[1148+h]=255-S->q[h];
  for(int x=1;x<=S->n;x++){ if(S->lab[x])D[x]=192+8*S->lab[x]; D[1024+x]=192+8*S->dg[x];D[1056+x]=255-8*S->rm[x];D[1088+x]=S->mk[x]; int o=occ(S,x); D[1120+x]=x==1?0:o>1?o:1; for(int y=1;y<=S->n;y++)D[32*x+y]=8*S->t[y][x]; }
  int m=1183; while(m&&!D[m])m--; char nm[32]; int l=sprintf(nm,"%d_%d",rootno,k); b1(s,'W');b1(s,l);bp(s,nm,l);le(s,m+1,2);bp(s,D,m+1); for(int i=0;i<4;i++)le(s,S->b.a[i],2); b1(s,S->nh); for(int i=0;i<S->nh;i++){const Hole*H_=&S->hs[i];b1(s,H_->l+1);b1(s,8*H_->l);for(int j=0;j<H_->l;j++)b1(s,8*H_->v[j]);} }
static void recZ(Bf*s,Un*u,int k){ char nm[32]; int l=sprintf(nm,"%d_%d",rootno,k); b1(s,'Z');b1(s,l);bp(s,nm,l);b1(s,N);le(s,per,2);le(s,u->ns,2);bp(s,u->st.b,u->st.n);le(s,u->nc,2);le(s,u->nf,4);le(s,u->nt,4);bp(s,u->t.b,u->t.n);bp(s,u->h.b,u->h.n);bp(s,u->c.b,u->c.n); }
static int rd2(const u8*p){ return p[0]|p[1]<<8; }
static void open_(Un*u,int k){ memset(u,0,sizeof*u); if(dec)return; NEED(k<nsrc,"unit"); const u8*z=src[k].Z; size_t q=2+z[1]; NEED(z[q]==N,"N"); per=rd2(z+q+1); q+=3; u->ns=rd2(z+q); u->st.b=(u8*)z+q+2; q+=2+4*u->ns; u->nc=rd2(z+q);u->nf=rd2(z+q+2)|rd2(z+q+4)<<16;u->nt=rd2(z+q+6)|rd2(z+q+8)<<16;q+=10; u->r=z;u->q=q;
  for(int i=0;i<u->nt;i++){int c=z[q];q+=c>=128?2:c==35?3:1;} u->hs=z;u->hq=q; for(int i=0;i<u->nf;i++)q+=(z[q]&3)==3?1+(N+3)/4+(N*(N-1)/2+7)/8:3+N; u->cq=q; u->st.n=0;u->nf=u->nc=u->nt=u->ns=0; }
static void finish(Un*u,const St*S);
#include "model.h"
static void finish(Un*u,const St*S){ int k=ndone; if(ndone==cdone){cdone=cdone*2+64;done=realloc(done,cdone*sizeof*done);} memset(&done[k],0,sizeof done[k]); if(dec){ recW(&done[k].W,S,k); recZ(&done[k].Z,u,k); done[k].ns=u->ns; done[k].ref=u->st; free(u->t.b);free(u->h.b);free(u->c.b); }
  else{ Bf w={0,0,0}; recW(&w,S,k); NEED(w.n==src[k].wn&&!memcmp(w.b,src[k].W,w.n),"state differs"); free(w.b); NEED(u->cq==src[k].zn,"record"); } ndone++; }

/* ---------- files ---------- */
static u8*slurp(const char*f,size_t*n){ FILE*g=fopen(f,"rb"); NEED(g,f); fseek(g,0,SEEK_END); *n=ftell(g); fseek(g,0,SEEK_SET); u8*b=malloc(*n+8); NEED(fread(b,1,*n,g)==*n,"read"); fclose(g); return b; }
static u32 r4(const u8**p){ u32 v=(*p)[0]|(*p)[1]<<8|(*p)[2]<<16|(u32)(*p)[3]<<24; *p+=4; return v; }
static void casefile(const char*f){ size_t n; const u8*b=slurp(f,&n),*p=b; NEED(r4(&p)==0x54414d31,"case"); N=r4(&p); for(int i=0;i<4;i++)J_[i]=r4(&p); for(int i=4;i<9;i++)zt[i]=r4(&p); for(int k=0;k<2;k++)grid(k,&p); ncl=r4(&p); cl=calloc(ncl,sizeof(Cl)); for(int i=0;i<ncl;i++){ Cl*c=cl+i; c->id=r4(&p); for(int k=4;k<8;k++)c->T[k]=r4(&p); c->rd=r4(&p); if(c->rd<8){ for(int q=0;q<3;q++)c->B[q]=r4(&p); for(int q=0;q<3;q++){c->x[q]=(u16*)p;p+=2*21760;} } } NEED((size_t)(p-b)==n,"case length"); }
static void b64(Bf*o,const Bf*in){ static const char A[]="ABCDEFGHIJKLMNOPQRSTUVWXYZabcdefghijklmnopqrstuvwxyz0123456789+/"; unsigned long m,c=in->n+in->n/100+4096; u8*z=malloc(c); NEED(!rawdeflate(in->b,in->n,z,c,&m,9),"deflate"); while(m%3)z[m++]=0; size_t l=m/3*4; le(o,l,4); if(o->n+l>o->cap){o->cap=(o->n+l)*2;o->b=realloc(o->b,o->cap);} u8*q=o->b+o->n; for(size_t i=0;i<m;i+=3){u32 v=z[i]|z[i+1]<<8|z[i+2]<<16;*q++=A[v&63];*q++=A[v>>6&63];*q++=A[v>>12&63];*q++=A[v>>18];} o->n+=l; free(z); }
#include "lanes.h"
static FILE*fo; static void flush_(Bf*o){ NEED(fwrite(o->b,1,o->n,fo)==o->n,"write"); o->n=0; }
int main(int c,char**v){ NEED(c==5,"arguments"); dec=v[1][0]=='d'; casefile(v[2]); coder(); coder0(); weights(); size_t n; u8*b=slurp(v[3],&n); const u8*p=b; Bf out={0,0,0}; if(dec){io=b;in_=n;ip=0;for(int i=0;i<4;i++)xx=xx<<8|io[ip++];} int ng=cnum(dec?0:r4(&p),1); size_t total=0; if(dec){fo=fopen(v[4],"wb");NEED(fo,"write");}
  for(int i=0;i<ng;i++){ /* a group: kind, class, roots (number, word, units), modules (units) */ int kind=cnum(dec?0:r4(&p),2); kind8=kind==8; int side=dec&&kind==1; int k=cnum(dec?0:r4(&p),3); const Cl*C=cl+k; if(kind8)tables8();else tables(C); int nr=cnum(dec?0:r4(&p),4),*R=malloc(nr*12+4); for(int j=0;j<nr;j++){R[3*j]=cnum(dec?0:r4(&p)-(j?R[3*j-3]:0),5)+(j?R[3*j-3]:0);R[3*j+1]=cnum(dec?0:r4(&p),6);R[3*j+2]=cnum(dec?0:r4(&p),7);} int nm=cnum(dec?0:r4(&p),8),*M=malloc(nm*4+4); for(int j=0;j<nm;j++)M[j]=cnum(dec?0:r4(&p),9); per=cnum(dec?0:r4(&p),10);
    int tu=0; for(int j=0;j<nr;j++)tu+=R[3*j+2]; if(side){ le(&out,kind,4);le(&out,k,4);le(&out,nr,4);for(int j=0;j<3*nr;j++)le(&out,R[j],4); } Bf S={0,0,0},rf={0,0,0}; Bf*Zs=calloc(nm,sizeof(Bf)); int mj=0,mk=0; const u8*sp=0,*zp=0; if(!dec){ src=realloc(src,(tu+1)*sizeof*src); size_t sl=r4(&p); sp=p; p+=sl; int u=0; const u8*e=sp+sl; while(sp<e){ const u8*q=sp; q+=2+q[1]; q+=2+rd2(q)+8; int nh=*q++; for(int h=0;h<nh;h++)q+=1+q[0]; src[u].W=sp;src[u++].wn=q-sp; sp=q; } NEED(u==tu,"states"); u=0;
      for(int j=0;j<nm;j++){ size_t zl=r4(&p); zp=p; p+=zl; for(int h=0;h<M[j];h++){ size_t l=zlen(zp); src[u].Z=zp;src[u++].zn=l;zp+=l; } NEED(zp==p,"units"); } NEED(u==tu,"units"); }
    for(int j=0;j<nr;j++){ rootno=R[3*j]; St s; root(&s,C,R[3*j+1]); ndone=0; nsrc=R[3*j+2]; Un u; int kk=nsrc-1; open_(&u,kk); walk(s,&u,5); finish(&u,&s); NEED(ndone==R[3*j+2],"number of units"); if(!dec)src+=ndone; else if(side){ lanes(C,&s,ndone,&out); total+=out.n; flush_(&out); for(int h=0;h<ndone;h++){free(done[h].W.b);free(done[h].Z.b);free(done[h].ref.b);} } else for(int h=0;h<ndone;h++){ bp(&S,done[h].W.b,done[h].W.n); while(mk==M[mj]){mj++;mk=0;} bp(&Zs[mj],done[h].Z.b,done[h].Z.n); mk++; le(&rf,done[h].ns,2); bp(&rf,done[h].ref.b,done[h].ref.n); free(done[h].W.b);free(done[h].Z.b);free(done[h].ref.b); } }
    if(!dec)src-=tu; else if(!side){ le(&out,kind,4);le(&out,k,4);le(&out,nr,4);for(int j=0;j<3*nr;j++)le(&out,R[j],4);le(&out,nm,4);for(int j=0;j<nm;j++)le(&out,M[j],4); b64(&out,&S); for(int j=0;j<nm;j++){b64(&out,&Zs[j]);free(Zs[j].b);} le(&out,rf.n,4);bp(&out,rf.b,rf.n); total+=out.n;flush_(&out); free(S.b);free(rf.b); } free(Zs);free(R);free(M); }
  if(!dec){NEED(p==b+n,"rest");flush1();} size_t l=dec?total:ip; if(!dec){fo=fopen(v[4],"wb");NEED(fo,"write");NEED(fwrite(io,1,l,fo)==l,"write");} NEED(!fclose(fo),"write");
  printf("%d groups %zu -> %zu\n",ng,n,l); if(nstep)printf("PATHS none %lld price %lld smaller %lld cut %lld map %lld dead %lld steps %lld longest %d\n",nkind[0],nkind[2],nkind[3],nkind[4],nkind[5],nkind[6],nstep,longest);
#ifdef STAT
  { double s=0; static const char*nm[64]={"head","op","third","fix","split","bank","unit","end","colour","relabel","mapnr","kind","a","b","d","t","w","l","u_w","u_l","quota","com","pack","joint"}; for(int i=0;i<64;i++)if(nb_[i]||cost_[i]>0){printf("%-8s %12.0f bytes %12lld decisions\n",nm[i]?nm[i]:"?",cost_[i]/8,nb_[i]);s+=cost_[i]/8;} printf("sum %.0f\n",s); }
#endif
  return 0; }
