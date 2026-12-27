/* cuts.h : the records of the cuts (kinds 0 PACK, 1 / 2 ANGLE, 3 / 4 JOINT; Tammes/BigCutK.lean, Tammes/JointCutK.lean) */
#include "short.h"
static u32 r4(const u8**p);
typedef struct{ int g,t; ll*U[4],*L[4],lo,hh; } Gr; static Gr gr[2];
static void grid(int k,const u8**p){ Gr*G=&gr[k]; G->g=r4(p); int t=G->t=G->g+1; for(int c=0;c<4;c++){G->U[c]=malloc(t*t*8);G->L[c]=malloc(t*t*8);} for(int j=0;j<t*t;j++)for(int c=0;c<4;c++){ int a=(int)r4(p),b=(int)r4(p); G->L[c][j]=(1<<18)-a;G->U[c][j]=(1<<18)+b; }
  G->lo=1LL<<62;G->hh=0; for(int i=0;i<t;i++)for(int a=0;a<t;a++)for(int b=0;a+b<t;b++){ ll x=G->L[0][i*t+a]+G->L[0][i*t+b]; if(x<G->lo)G->lo=x; if(x>G->hh)G->hh=x; } }
typedef struct{ int nf,cnt[33]; u8 f[64][3]; } Fc;
static void faces(const St*S,Fc*F){ F->nf=0; memset(F->cnt,0,sizeof F->cnt); for(int b=2;b<=S->n;b++)for(int a=1;a<b;a++){ int d=S->t[a][b]; if(d>a){ u8*f=F->f[F->nf++]; f[0]=a;f[1]=b;f[2]=d; F->cnt[a]++;F->cnt[b]++;F->cnt[d]++; } } }
typedef struct{ int kind,m,nr; ll w[37],l[37],u[4],com[3]; int ne; u8 ed[96][2]; ll e[96][4]; ll ys[33]; int rg[8][3]; } Cut;
static UU sgn26(ll v){ return v<0?(UU)(-v)|1<<26:(UU)v; }
static UU recd(ll a,ll b,ll c,ll x){ return (UU)a|sgn26(b)<<26|sgn26(c)<<53|sgn26(x)<<80; }
static UU slot(ll w,ll l){ return (UU)(-w)|(UU)(l+(1LL<<42))<<23; }
static ll addl(const Gr*G,ll*s,int c,ll v){ if(!v)return 0; ll a=v<0?-v:v; const ll*x=v<0?G->L[c]:G->U[c]; for(int j=0;j<G->t*G->t;j++)s[j]+=a*x[j]; return a; }
/* the largest value of s0 + s1 + s2 over the grid of the triples with the same first index; parts that cannot reach the value found so far are left out */
static ll top3(const Gr*G,ll s[3][1089]){ int t=G->t; ll m=-(1LL<<62),mi[33],my[33],mz[33]; for(int i=0;i<t;i++){ ll a[3]; for(int p=0;p<3;p++){a[p]=s[p][i*t];for(int j=1;j<t;j++)if(s[p][i*t+j]>a[p])a[p]=s[p][i*t+j];} mi[i]=a[0]+a[1]+a[2];my[i]=a[1];mz[i]=a[2]; }
  for(;;){ int i=0; for(int j=1;j<t;j++)if(mi[j]>mi[i])i=j; if(mi[i]<=m)return m; mi[i]=-(1LL<<62); const ll*x=s[0]+i*t,*y=s[1]+i*t,*z=s[2]+i*t; for(int a=0;a<t;a++)if(x[a]+my[i]+mz[i]>m)for(int b=0;a+b<t;b++){ ll v=x[a]+y[b]+z[t-1-a-b]; if(v>m)m=v; } } }
static ll load(const Cut*c,const St*S,u64 M){ ll v=0; for(int x=1;x<=S->n;x++)if(M>>x&1)v+=c->ys[x]; for(int i=0;i<c->nr;i++){ int x=c->rg[i][0]; u64 X=(u64)1<<x; for(int b=1;b<=S->n;b++)if(S->t[x][b])X|=(u64)1<<b; if(X&M)v+=c->rg[i][2]; } return v; }
static ll al(ll t,ll w,ll l){ return -w*t+(1LL<<43)-(l+(1LL<<42))+w*(1LL<<19); }
static int bel(const Gr*G,const ll*p,const ll*z){ return (p[0]==z[0]&&p[1]==z[1])||(al(G->lo,p[0],p[1])<=al(G->lo,z[0],z[1])&&al(G->hh,p[0],p[1])<=al(G->hh,z[0],z[1])); }
/* the numbers of ANGLE or JOINT as they are stored in the unit; lab1: the degree of vertex 1 */
static void build(const St*S,const Cut*c,int lab1,Bf*o){ const Gr*G=&gr[c->kind==1||c->kind==3?0:1]; int jo=c->kind>2,k=S->n; static Fc F; faces(S,&F); static signed char ix[33][33]; memset(ix,-1,sizeof ix); for(int i=0;i<c->ne;i++)ix[c->ed[i][0]][c->ed[i][1]]=i; static BV x; static ll s[3][1089]; ll K=3LL*c->m;
  b1(o,jo?16:12); vnum(o,c->kind); vnum(o,F.nf); x.n=0;
  for(int q=0;q<F.nf;q++){ const u8*f=F.f[q]; ll sm=0,fl=jo?load(c,S,(u64)1<<f[0]|(u64)1<<f[1]|(u64)1<<f[2]):0; memset(s,0,sizeof s);
    for(int p=0;p<3;p++){ int u=f[p],v=f[(p+1)%3],lo=u<v?u:v,hi=u<v?v:u,i=ix[lo][hi]; ll r[4]; for(int j=0;j<4;j++)r[j]=i>=0?c->e[i][j]:j<3?c->com[j]:0; if(u>v)r[3]=-r[3];
      if(jo){ ll e=i>=0?load(c,S,(u64)1<<u|(u64)1<<v):K; r[0]=J_[1]*(c->w[u]+c->w[v]+r[0])+2*J_[1]*(fl-K);r[1]*=J_[1];r[2]=J_[1]*r[2]+J_[2]*(e-fl);r[3]*=J_[1]; } else sm+=addl(G,s[p],0,c->w[u]+c->w[v]);
      for(int j=0;j<4;j++)sm+=addl(G,s[p],j,r[j]); }
    ll M=top3(G,s)-(sm<<18)+(1LL<<46)-(jo?J_[3]*fl:0); NEED(M>=0&&M<1LL<<48,"face"); vput(&x,58*q,10,32*f[1]+f[0]);vput(&x,58*q+10,48,M); }
  vput(&x,58*F.nf,10,1023); vout(o,&x,0); vnum(o,c->ne); x.n=0; for(int i=0;i<c->ne;i++){vput(&x,117*i,107,recd(c->e[i][0],c->e[i][1],c->e[i][2],c->e[i][3]));vput(&x,117*i+107,10,32*c->ed[i][1]+c->ed[i][0]);} vout(o,&x,1);
  x.n=0; for(int i=1;i<=k;i++)vput(&x,66*i,66,slot(c->w[i],c->l[i])); vout(o,&x,1); x.n=0; if(k<N)for(int j=0;j<4;j++)vput(&x,66*j,66,slot(c->w[k+1+j],c->l[k+1+j])); vout(o,&x,1); x.n=0; for(int j=0;j<4;j++)vput(&x,48*j,48,c->u[j]); vout(o,&x,1);
  ll sl[40][2],ln[40][2]; int ns=0,nl=0; for(int i=1;i<=k;i++){int h=i==1?lab1:S->lab[i];if(!h||F.cnt[i]!=h){sl[ns][0]=c->w[i];sl[ns++][1]=c->l[i];}} if(k<N)for(int j=0;j<4;j++)if(S->q[j+4]){sl[ns][0]=c->w[k+1+j];sl[ns++][1]=c->l[k+1+j];}
  for(int i=1;i<ns;i++)for(int j=i;j>0;j--){ ll*a=sl[j-1],*b=sl[j]; ll p=al(G->lo,a[0],a[1])+al(G->hh,a[0],a[1]),q=al(G->lo,b[0],b[1])+al(G->hh,b[0],b[1]); int less=q!=p?q>p:b[0]!=a[0]?b[0]<a[0]:b[1]<a[1]; if(!less)break; ll z0=a[0],z1=a[1];a[0]=b[0];a[1]=b[1];b[0]=z0;b[1]=z1; }
  for(int i=0;i<ns;i++){ int b=0; for(int j=0;j<nl;j++)b|=bel(G,sl[i],ln[j]); if(b)continue; int n=0; for(int j=0;j<nl;j++)if(!bel(G,ln[j],sl[i])){ln[n][0]=ln[j][0];ln[n++][1]=ln[j][1];} ln[n][0]=sl[i][0];ln[n++][1]=sl[i][1];nl=n; }
  if(!nl){ln[0][0]=ln[0][1]=0;nl=1;} vnum(o,nl-1); x.n=0; for(int i=0;i<nl;i++)vput(&x,66*i,66,slot(ln[i][0],ln[i][1])); vout(o,&x,1); vnum(o,recd(c->com[0],c->com[1],c->com[2],0));
  { int t=G->t; static ll f[33][33]; ll sm=0,H_=-(1LL<<62); memset(s,0,sizeof s); for(int p=0;p<3;p++)for(int j=0;j<3;j++)sm+=addl(G,s[p],j,c->com[j]); for(int i=0;i<t;i++){ for(int a=0;a<t;a++)for(int b=0;a+b<t;b++){ ll T=G->L[0][i*t+a]+G->L[0][i*t+b]; ll m=al(T,ln[0][0],ln[0][1]); for(int j=1;j<nl;j++){ll y=al(T,ln[j][0],ln[j][1]);if(y>m)m=y;} f[a][b]=f[b][a]=m; }
      for(int a=0;a<t;a++)for(int b=0;a+b<t;b++){ int d=t-1-a-b; ll y=f[a][b]+f[b][d]+f[d][a]+s[0][i*t+a]+s[1][i*t+b]+s[2][i*t+d]; if(y>H_)H_=y; } } vnum(o,H_-(sm<<18)); }
  if(jo){ vnum(o,c->m); x.n=0; for(int i=1;i<=k;i++)vput(&x,16*i,16,c->ys[i]); vout(o,&x,1); vnum(o,c->nr); x.n=0; for(int i=0;i<c->nr;i++)vput(&x,32*i,32,c->rg[i][0]|c->rg[i][1]<<5|(u32)c->rg[i][2]<<10); vout(o,&x,1); } }
#define C3(a,b,d) ((u32[3]){hsh(a,1),hsh(b,2),hsh(d,3)})
#define C4(a,b,d,e) ((u32[4]){hsh(a,1),hsh(b,2),hsh(d,3),hsh(e,4)})
static u32 mk3(u32 a,u32 b,u32 d){ return hsh(hsh(a,b),d); }
static int lz(ll v){ return blen(v<0?-v:v); }
/* the record of the kind 7: a witness of the rule of the representative (Tammes/RepKernel.lean): centre y, first neighbour u, orientation g, vertices Q whose words are read */
static void wit(const St*S,const u8*in,size_t*q,Bf*o){ static int py=0; int k=S->n,l=0; UU v=0; if(!dec){ l=in[*q+1]|in[*q+2]<<8; NEED(l<=16,"witness"); for(int i=0;i<l;i++)v|=(UU)in[*q+3+i]<<8*i; }
  id_=29; int y=tree((int)(v>>3&31),5,411,4,C4(mk3(1,k,0),mk3(2,py,k),mk3(3,py,0),4)); int u=tree((int)(v>>8&31),5,412,3,C3(mk3(5,y,k),mk3(6,y,py),mk3(7,y==1,k))); int g=bit((int)(v>>13&1),413,2,C3(mk3(8,u,y),mk3(9,y==1,0),0)); py=y;
  int n=0; if(!dec)while(n<7&&(v>>(16+8*n)&255))n++; n=tree(n,3,414,2,C3(mk3(10,y==1,0),mk3(11,k,y==1),0)); UU r=7|(UU)y<<3|(UU)u<<8|(UU)g<<13; int x=0; for(int i=0;i<n;i++){ x=tree((int)(v>>(19+8*i)&31),5,415,3,C3(mk3(12,x,i),mk3(13,k,x),mk3(14,x,n-i))); r|=(UU)(8*x)<<(16+8*i); }
  int m=0; while(r>>8*m&&m<16)m++; NEED(dec||(r==v&&m==l),"witness differs"); b1(o,1); le(o,m,2); for(int i=0;i<m;i++)b1(o,(int)(r>>8*i&255)); if(!dec)*q+=3+l; }
static void cut(const St*S,int lab1,const u8*in,size_t*q,Bf*o){ { static int pw=0; id_=30; int is=!dec&&in[*q]==1&&(in[*q+3]&7)==7; is=bit(is,410,2,C3(mk3(1,S->n,pw),mk3(2,pw,0),0)); pw=is; if(is){ wit(S,in,q,o); return; } } static Cut c; static int pk=0; const u8*d[16]; int dl[16],nd=0; int k=S->n; const u8*z0=in?in+*q:0; if(!dec){ nd=in[(*q)++]; NEED(nd==1||nd==7||nd==12||nd==16,"cut"); for(int i=0;i<nd;i++){dl[i]=in[*q]|in[*q+1]<<8;d[i]=in+*q+2;*q+=2+dl[i];} }
  int sh=!dec&&nd==1; if(sh){ static u8_ xo[16][SHB]; static int xl[16]; nd=lengthen(N,d[0],dl[0],xo,xl); for(int i=0;i<nd;i++){d[i]=xo[i];dl[i]=xl[i];} } /* the short form (short.h): read and written as the usual list */
#define D(i,p,n) (dec?0:(ll)vget(d[i],dl[i],p,n))
  static Fc F; id_=11; int kind=c.kind=tree(D(0,0,8),3,100,3,C3(pk,mk3(1,k,pk),mk3(2,S->nh,k))); pk=kind; sh=bit(sh,401,1,C3(201,kind,0)); Bf b={0,0,0};
  if(kind==0){ id_=22; faces(S,&F); int nr=unum(D(3,0,32),101,2,C3(1,k,0)),m=unum(D(5,0,32),102,2,C3(3,nr,0)); int z=0; if(!dec)for(int i=4;i<9;i++)if((ll)vget(d[6],dl[6],0,64)==zt[i])z=i; NEED(dec||z,"price"); z=tree(z,4,103,2,C3(5,m,0)); static BV rw; rw.n=0; int pd=0,px=0,la=0;
    for(int j=0;j<nr;j++){ int kd=tree(D(4,24*j,2),2,104,3,C3(mk3(7,pd,0),mk3(8,j,0),mk3(9,pd,la))),x=tree(D(4,24*j+2,5),5,105,3,C3(mk3(10,kd,0),mk3(11,kd,px),mk3(12,S->n,kd))),y=0; if(kd==1)y=tree(D(4,24*j+7,5),5,106,2,C3(mk3(13,x,0),mk3(14,k,0),0)); if(kd==2)for(int b=k;b;b--)if(S->t[x][b])y=b;
      int a=unum(D(4,24*j+12,12),107,3,C3(mk3(15,kd,lz(m)),mk3(16,la,kd),mk3(17,m,kd))); pd=kd;px=x;la=lz(a); vput(&rw,24*j,24,kd|x<<2|y<<7|a<<12); }
    static BV fl; fl.n=0; for(int i=0;i<F.nf;i++)vput(&fl,10*i,10,32*F.f[i][1]+F.f[i][0]); vput(&fl,10*F.nf,10,1023); b1(&b,7);vnum(&b,0);vnum(&b,F.nf);vout(&b,&fl,0);vnum(&b,nr);vout(&b,&rw,1);vnum(&b,m);vnum(&b,zt[z]); }
  else{ faces(S,&F); int cl_[37]; for(int i=1;i<=k;i++){int h=i==1?lab1:S->lab[i];cl_[i]=h&&F.cnt[i]==h;} int K=k<N?k+4:k; for(int i=k+1;i<=K;i++)cl_[i]=2; memset(c.w,0,sizeof c.w);memset(c.l,0,sizeof c.l);
    c.m=c.nr=0; memset(c.ys,0,sizeof c.ys); if(kind>2){ id_=23; c.m=unum(D(12,0,32),110,1,C3(20,0,0)); int pz=0; for(int i=1;i<=k;i++){ c.ys[i]=unum(D(13,16*i,16),111,3,C3(mk3(21,cl_[i],pz),mk3(22,S->lab[i],cl_[i]),mk3(23,lz(c.m),cl_[i])));pz=c.ys[i]!=0; } c.nr=tree(D(14,0,4),4,112,1,C3(24,0,0)); int p=0; for(int i=0;i<c.nr;i++){ int x=tree(D(15,32*i,5),5,113,2,C3(mk3(25,p,0),26,0)); int y=0; for(int b=k;b;b--)if(S->t[x][b])y=b; c.rg[i][0]=p=x;c.rg[i][1]=y;c.rg[i][2]=unum(D(15,32*i+10,16),114,2,C3(mk3(27,lz(c.m),0),28,0)); } }
    /* a finished map with a single certificate: no prices, all numbers multiples of 512; the weights near the last weight of the same degree, the edges by the degrees of the four vertices around them */
    int late=kind<3&&!S->nh&&k==N; if(late){ if(!dec){ for(int i=1;i<=N&&late;i++)if((ll)(vget(d[5],dl[5],66*i+23,43))!=1LL<<42||(vget(d[5],dl[5],66*i,23)&511))late=0; for(int j=0;j<4;j++)if(vget(d[7],dl[7],48*j,48)!=(UU)1<<47)late=0; if(vget(d[10],dl[10],0,107))late=0;
        int ne=(int)vget(d[3],dl[3],0,16); for(int i=0;i<ne&&late;i++){UU r=vget(d[4],dl[4],117*i,107); if((ll)(r&((1<<26)-1))%512||(ll)(r>>26&((1<<26)-1))%512||(ll)(r>>53&((1<<26)-1))%512||(ll)(r>>80&((1<<26)-1))%512)late=0;} } id_=24; late=bit(late,400,1,C3(200,0,0)); }
    if(late){ static ll pw[9]={400,400,400,400,400,400,400,400,400}; int dg[33]; for(int i=1;i<=N;i++)dg[i]=i==1?lab1:S->lab[i];
      for(int i=1;i<=N;i++){ int h=dg[i]; ll w=dec?0:(ll)vget(d[5],dl[5],66*i,23)>>9; w=pw[h]+snum(w-pw[h],401,3,C3(mk3(201,h,0),mk3(202,0,0),mk3(203,h,i<9?i:9))); pw[h]+=(w-pw[h])/4; c.w[i]=-512*w; }
      for(int j=0;j<4;j++){c.u[j]=1LL<<47;c.w[N+1+j]=0;} for(int j=0;j<3;j++)c.com[j]=0; c.ne=0; for(int b=2;b<=N;b++)for(int a=1;a<b;a++)if(S->t[a][b]){c.ed[c.ne][0]=a;c.ed[c.ne++][1]=b;} int p1=0,p2=0,p3=0;
      for(int i=0;i<c.ne;i++){ int u=c.ed[i][0],v=c.ed[i][1],x1=S->t[u][v],x2=S->t[v][u],D1=8*dg[u]+dg[v],D2=8*dg[x1]+dg[x2],W=(int)(-(c.w[u]+c.w[v])/512/64),W2=(int)(-(c.w[x1]+c.w[x2])/512/64); UU r=dec?0:vget(d[4],dl[4],117*i,107); ll a=(ll)(r&((1<<26)-1))>>9,b=(ll)(r>>26&((1<<26)-1))>>9,e=(ll)(r>>53&((1<<26)-1))>>9,t=(ll)(r>>80&((1<<26)-1))>>9; if(r>>52&1)b=-b; if(r>>79&1)e=-e; if(r>>106&1)t=-t; ll*x=c.e[i]; int dd=(int)((c.w[u]-c.w[v])/512/32);
        id_=25; x[0]=unum(a,402,1,C3(mk3(210,p1,0),0,0)); p1=x[0]!=0; id_=26; x[1]=snum(b,403,4,C4(mk3(211,D1,D2),mk3(212,W,W2),mk3(213,W-W2,0),mk3(214,D1,W-W2)));
        id_=27; int l1=lz(x[1]); x[2]=snum(e,404,4,C4(mk3(215,l1,W-W2),mk3(216,l1,0),mk3(217,D1,l1),mk3(218,W,mk3(W2,l1,0)))); id_=28; x[3]=snum(t,405,4,C4(mk3(219,dd,0),mk3(220,D1,D2),mk3(221,l1,lz(x[2])),mk3(222,dd,mk3(D1,0,0)))); (void)p2;(void)p3;
        for(int j=0;j<4;j++)x[j]*=512; } }
    else {
    /* the scale s: most closed vertices have l = -327680 s */
    static ll sc=9216; ll s=sc,v[37]; if(!dec){ int n=0; for(int i=1;i<=K;i++){ll W=i<=k?(ll)vget(d[5],dl[5],66*i,23):(ll)vget(d[6],dl[6],66*(i-k-1),23),l=(ll)(i<=k?vget(d[5],dl[5],66*i+23,43):vget(d[6],dl[6],66*(i-k-1)+23,43))-(1LL<<42);c.w[i]=-W;c.l[i]=l;} s=0; for(int i=1;i<=K&&!s;i++)if(cl_[i]==1&&c.l[i]<0&&c.l[i]%327680==0)s=-c.l[i]/327680; if(!s)s=1; (void)n; } (void)v;
    id_=16; if(!bit(s==sc,120,1,C3(30,0,0)))s=unum(s,121,1,C3(31,0,0)); sc=s; int ls=blen(s); ll mr[40],lw[40]; int nm=1; mr[0]=-327680*s; lw[0]=-s; int ph=0,pi=0; ll pw=-s;
    for(int i=1;i<=K;i++){ int h=i>k?8+i-k:S->lab[i],o_=h&&i<=k?h-F.cnt[i]:9; /* l: an earlier value or a new one */ int j=-1; id_=17; if(!dec)for(int a=0;a<nm;a++)if(mr[a]==c.l[i]){j=a;break;} int a=0; for(;;a++){ if(a==nm)break; int e=a<6?a:6; if(bit(a==j,130+e,4,C4(mk3(32,e,cl_[i]),mk3(33,mk3(e,cl_[i],ph),pi),mk3(34,mk3(e,o_,h),nm),mk3(35,mk3(e,ph,nm),mk3(cl_[i],pi,0)))))break; }
      if(a==nm){ ll x=c.l[i]; int p=nm>1; x=snum(x-mr[p],138,2,C3(mk3(36,p,ls),37,0))+mr[p]; c.l[i]=x; for(int b=nm;b>1;b--){mr[b]=mr[b-1];lw[b]=lw[b-1];} if(nm<39)nm++; mr[1]=x; lw[1]=0; ph=7; id_=16; c.w[i]=-(ll)unum(-c.w[i],139,2,C3(mk3(38,ls,cl_[i]),39,0)); lw[1]=c.w[i]; }
      else{ c.l[i]=mr[a]; ll w0=lw[a]; int same=a>0; ll cap=-s; id_=16; /* w: the same as the last one with this l, or the cap, or new */
        if(bit(c.w[i]==w0,140+same,4,C4(mk3(40,same,cl_[i]),mk3(41,mk3(same,o_,h),pi),mk3(42,mk3(same,pi,cl_[i]),ph),mk3(43,i-k,h))))c.w[i]=w0; else if(w0!=cap&&bit(c.w[i]==cap,142,3,C3(mk3(44,same,cl_[i]),mk3(45,o_,h),mk3(46,pi,ph))))c.w[i]=cap; else c.w[i]=(same?w0:pw)+snum(c.w[i]-(same?w0:pw),143+same,3,C3(mk3(47,ls,same),mk3(48,ls,mk3(same,cl_[i],h)),mk3(49,ls,lz(pw-w0)))); 
        pi=c.w[i]==w0?1:c.w[i]==cap?2:0; for(int b=a;b>1;b--){mr[b]=mr[b-1];lw[b]=lw[b-1];} if(a>0)mr[1]=c.l[i],lw[1]=c.w[i]; else lw[0]=c.w[i]; ph=a<6?a:6; } if(cl_[i]==1)pw=c.w[i]; }
    id_=20; for(int j=0;j<4;j++){ ll x=D(7,48*j,48); if(j==0){ll y=x-(1LL<<47);c.u[0]=snum(y,150,1,C3(mk3(50,ls,0),0,0))+(1LL<<47);} else{ int b=0,nb=nm<4?nm:4; if(!dec)for(int a=1;a<nb;a++){ll p=x-c.u[j-1]-mr[a],r=x-c.u[j-1]-mr[b];if((p<0?-p:p)<(r<0?-r:r))b=a;} static int pb=0; if(nm<2)b=0; b=tree(b,2,151,2,C3(mk3(51,j,pb),mk3(52,nm<4?nm:4,pb),0)); pb=b; c.u[j]=c.u[j-1]+mr[b]+snum(x-c.u[j-1]-mr[b],152,2,C3(mk3(53,j,0),mk3(54,ls,b),0)); } }
    if(k==N){}
    id_=21; int l1=0; for(int j=0;j<3;j++){ UU r=dec?0:vget(d[10],dl[10],0,107); ll a=j==0?(ll)(r&((1<<26)-1)):(ll)(r>>(j==1?26:53)&((1<<26)-1)); if(j&&(r>>(j==1?52:79)&1))a=-a; c.com[j]=snum(a,155+j,2,C3(mk3(55,j,ls),mk3(56,j,l1),0)); l1=lz(c.com[j]); }
    c.ne=0; for(int b=2;b<=k;b++)for(int a=1;a<b;a++)if(S->t[a][b]&&S->t[b][a]){c.ed[c.ne][0]=a;c.ed[c.ne++][1]=b;} NEED(dec||vget(d[3],dl[3],0,16)==(UU)c.ne,"edges"); int six=1; if(!dec)for(int i=0;i<c.ne;i++){ UU r=vget(d[4],dl[4],117*i,107); if((ll)(r>>26&((1<<26)-1))%6)six=0; } id_=13; six=bit(six,158,1,C3(57,0,0)); int p1=0,p2=0,p3=0,pz=0;
    for(int i=0;i<c.ne;i++){ int u=c.ed[i][0],v=c.ed[i][1],cc=(cl_[u]==1)+(cl_[v]==1); UU r=dec?0:vget(d[4],dl[4],117*i,107); ll a=(ll)(r&((1<<26)-1)),b=(ll)(r>>26&((1<<26)-1)),e=(ll)(r>>53&((1<<26)-1)),t=(ll)(r>>80&((1<<26)-1)); if(r>>52&1)b=-b; if(r>>79&1)e=-e; if(r>>106&1)t=-t; ll*x=c.e[i];
      id_=12; x[0]=unum(a,160,3,C3(mk3(60,cc,pz),mk3(61,ls,0),mk3(62,mk3(S->lab[u],S->lab[v],0),cc))); pz=x[0]!=0; int sw=(int)(-(c.w[u]+c.w[v])*8/s);
      id_=13; if(six)b/=6; x[1]=snum(b,161,4,C4(mk3(63,cc,pz),mk3(64,ls,p1),mk3(65,mk3(sw,pz,0),cc),mk3(66,ls,sw))); p1=lz(x[1]); int qb=(int)((x[1]*(six?6:1)*32)/s); if(six)x[1]*=6;
      id_=14; x[2]=snum(e,162,4,C4(mk3(67,ls,qb),mk3(68,ls,p2),mk3(69,mk3(ls,sw,0),qb/2),mk3(70,mk3(cc,ls,0),p1))); p2=lz(x[2]); id_=15; x[3]=snum(t,163,3,C3(mk3(71,ls,0),mk3(72,ls,p3),mk3(73,mk3(cc,ls,0),qb/4))); p3=lz(x[3]); }
    }
    build(S,&c,lab1,&b); }
  if(sh){ const u8*e[16]; int el[16],n=b.b[0]; size_t y=1; for(int i=0;i<n;i++){el[i]=b.b[y]|b.b[y+1]<<8;e[i]=b.b+y+2;y+=2+el[i];} static u8_ x[SHB]; U128 loss; NEED(shorten(N,n,e,el,x,&loss),"short"); int m=SHB; while(m&&!x[m-1])m--; b.n=0; b1(&b,1); le(&b,m,2); bp(&b,x,m); }
  if(!dec){ NEED((size_t)(in+*q-z0)==b.n&&!memcmp(z0,b.b,b.n),"cut differs"); } else bp(o,b.b,b.n); free(b.b); }
#undef D
