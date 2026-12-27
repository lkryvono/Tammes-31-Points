/* lanes.h : the search of one root as paths that the kernel follows side by side (Tammes/LaneK.lean, Tammes/LaneG.lean), from the units of the root.

   The units describe a tree: a step chooses a side of a hole, a forced degree or the price of a closed star. A path of this tree is a list of slots;
   a slot is a triangle x, y, c and possibly an event before it (a degree, or a set of vertices that separates a part of the holes). The kernel makes the same slot of
   thousands of paths at once. Its rules differ a little from the rules of the units, so the program follows both states: a branch that is closed for the kernel already
   is left out, and a branch that is open only for the kernel is closed by a small search. Nothing here has to be trusted: the kernel checks the paths.
   The result for a root is a text with its first state, the list of the stars whose prices are used, and blocks of paths; all texts are deflate + base64. */
#define JH 5
static u32 NM; static int ND[9];
typedef struct{ u32 u,C,s[JH],q[32],t[32],P[5][32],G[10],L[8]; int cnt[8]; } Lz; /* known vertices, closed ones, sets, neighbours, successors by bits, degrees at least k, degrees */
typedef struct{ u32 op[8],R1,R2,OK; int noopt; } Cs;
typedef struct{ u32 e,t; } Sl;             /* event; x | y << 5 | c << 10 */
typedef struct{ u32 k0,key; V p; } Sb;     /* centre | first neighbour << 5; word; price */
typedef struct{ Sl*s; Sb*b; int ns,nb,kind,co; u32 ref,ex; } La; /* kinds: 0 no third vertex, 2 price, 3 witness, 4 cut, 5 finished map, 6 dead */
static La*ln; static int nln,cln; static Sl P_[256]; static int nP; static Sb B_[256]; static int nB; static Lz Z0;
static int pop(u32 x){ return __builtin_popcount(x); }
static u32 one(u32 a){ return a&(a-1)?0:a; }
static u32 labs_(const Lz*z){ return z->L[4]|z->L[5]|z->L[6]|z->L[7]; }
static void recount(Lz*z){ for(int d=4;d<8;d++)z->cnt[d]=pop(z->L[d]); }
static int next_(const Lz*z,int v,int x){ int y=0; for(int c=0;c<5;c++)y|=(z->P[c][v]>>x&1)<<c; return y; }
/* the possible degrees; enter: degrees that are forced are written down */
static Cs clos(Lz*z,int enter){ Cs c; u32 U=z->u&~labs_(z),M[8],all=0; for(int d=4;d<8;d++){ c.op[d]=z->cnt[d]<ND[d]?U&~z->G[d+1]:0; M[d]=z->L[d]|c.op[d]; all|=c.op[d]; } c.noopt=(U&~all)!=0; c.R1=c.R2=c.OK=0;
  for(int d=4;d<8;d++){ c.R1|=M[d]&~z->G[d]; c.R2|=M[d]&~z->G[d-1]; c.OK|=M[d]&z->G[d]&~z->G[d+1]; } if(enter)for(int d=4;d<8;d++){ u32 o=0; for(int e=4;e<8;e++)if(e!=d)o|=c.op[e]; z->L[d]|=c.op[d]&~o; } return c; }
static int dead_(const Lz*z){ if(z->C&~labs_(z))return 1; for(int d=4;d<8;d++)if((z->L[d]&z->G[d+1])||(z->C&z->L[d]&~z->G[d])||z->cnt[d]>ND[d])return 1; if(z->C==z->u&&z->u!=NM)return 1; Lz y=*z; return clos(&y,0).noopt; }
static u32 hsetP(const Lz*z,u32 m){ u32 r=z->u; for(int j=0;j<JH;j++)if(!(m&~z->s[j]))r&=z->s[j]; return r; }
/* the third vertices of the side x y that the kernel does not exclude */
static u32 filt(const Lz*z,const Cs*c,int x,int y){ u32 X=1u<<x,Y=1u<<y,HH=hsetP(z,X|Y),qx=z->q[x],tx=z->t[x],qy=z->q[y],ty=z->t[y],nx=qx|tx,ny=qy|ty; NEED(HH,"no set for a side"); NEED(!(qx&Y)&&(tx&Y),"side");
  u32 old=z->u&~z->C&HH&~X&~Y&~qy&~tx,A=nx&ny,t3=ty&~qy&qx&~tx&HH; int rx=(c->R1&X)!=0,ry=(c->R1&Y)!=0; if(ry)A|=nx&~ny&c->R1; if(rx)A|=ny&~nx&c->R1; if(rx&&ry)A|=~nx&~ny&c->R2; A&=old; if(t3)A&=t3;
  if(!(c->OK&Y))A&=~one((qy^ty)&~X); if(!(c->OK&X))A&=~one((qx^tx)&~Y); if(rx&&ry&&!t3)A|=z->u<<1&~z->u&NM; return A; }
static void tri(Lz*z,int x,int y,int c){ u32 X=1u<<x,Y=1u<<y,K=1u<<c,qx=z->q[x],tx=z->t[x],qy=z->q[y],ty=z->t[y],qc=z->q[c],tc=z->t[c],g[10]; int kx=((qx|tx)&K)!=0,ky=((qy|ty)&K)!=0; u32 e1=(kx?0:X)|(ky?0:Y)|(kx!=ky?K:0),e2=kx||ky?0:K; if(!kx&&!ky)e1|=K;
  for(int k=1;k<9;k++)g[k]=z->G[k]|(e1&(k>1?z->G[k-1]:~0u))|(e2&(k>2?z->G[k-2]:~0u)); for(int k=1;k<9;k++)z->G[k]=g[k];
  z->q[x]|=Y;z->q[y]|=K;z->q[c]|=X;z->t[y]|=X;z->t[c]|=Y;z->t[x]|=K; for(int b=0;b<5;b++){ if(c>>b&1)z->P[b][y]|=X; if(x>>b&1)z->P[b][c]|=Y; if(y>>b&1)z->P[b][x]|=K; } z->u|=K; for(int j=0;j<JH;j++)if(!((X|Y)&~z->s[j]))z->s[j]|=K;
  u32 n3=0; if((qx|Y)==(tx|K))n3|=X; if((qy|K)==(ty|X))n3|=Y; if((qc|X)==(tc|Y))n3|=K; z->C|=n3; u32 A=labs_(z); for(int d=4;d<8;d++)z->L[d]|=n3&~A&z->G[d]&~z->G[d+1]; }
static u32 exits(const Lz*z,u32 sj,u32 P){ u32 W=0,Q=sj&~P; for(int v=1;v<=N;v++)if(Q>>v&1)W|=z->q[v]^z->t[v]; return W&P; }
static void splitH(Lz*z,u32 P){ u32 S=hsetP(z,P),W=exits(z,S,P); NEED(!W||one(W),"two exits"); u32 R=(S&~P)|W; for(int j=0;j<JH;j++)if(!(P&~z->s[j]))z->s[j]=P; for(int j=JH-1;j>0;j--)z->s[j]=z->s[j-1]; z->s[0]=R; }
static void run(Lz*z,Sl s){ clos(z,1);recount(z); if(s.e&1){ int v=s.e>>1&31,d=s.e>>8&7; Cs c=clos(z,0); NEED(c.op[d]>>v&1,"event"); z->L[d]|=1u<<v;z->cnt[d]++; } else if(s.e)splitH(z,s.e); clos(z,1); if(s.t>>10)tri(z,s.t&31,s.t>>5&31,s.t>>10); recount(z); }
static void put(Lz*z,u32 e,u32 t){ NEED(nP<256,"path"); P_[nP].e=e;P_[nP].t=t; run(z,P_[nP++]); }
static Lz look(const Lz*z){ Lz y=*z; clos(&y,1);recount(&y); return y; }
static void out_(int kind,u32 ref,int co){ NEED(nP<63,"path too long"); if(nln==cln){cln=cln*2+1024;ln=realloc(ln,cln*sizeof*ln);} La*l=ln+nln++; l->s=malloc(nP*sizeof(Sl)+nB*sizeof(Sb)+8); l->b=(Sb*)(l->s+nP); memcpy(l->s,P_,nP*sizeof(Sl)); memcpy(l->b,B_,nB*sizeof(Sb)); l->ns=nP;l->nb=nB;l->kind=kind;l->ref=ref;l->co=co;l->ex=0; }
static void cutback(int m){ while(nln>m)free(ln[--nln].s); }
/* a state that is open only for the kernel: closed at once, after an empty slot, or by a small search */
static int close_(Lz z,int dep){ int U=nP; for(int e=0;e<3;e++){ if(dead_(&z)){out_(6,0,0);nP=U;return 1;} Lz y=look(&z); clos(&y,1);recount(&y); if(!memcmp(&y,&z,sizeof y))break; put(&z,0,0); } int r=0; if(dep>0){
    Lz y=look(&z); Cs c=clos(&y,1); int bx=0,by=0,bn=99; for(int x=1;x<=N;x++)for(u32 d=z.t[x]&~z.q[x];d;d&=d-1){ int v=__builtin_ctz(d); if(!hsetP(&z,1u<<x|1u<<v))continue; int n=pop(filt(&y,&c,x,v)); if(n<bn){bn=n;bx=x;by=v;} }
    if(!bn){ Lz w=z; put(&w,0,bx|by<<5); out_(0,0,0); r=1; } else if(bn<=3){ int m=nln,V_=nP; r=1; for(u32 A=filt(&y,&c,bx,by);A&&r;A&=A-1){ Lz w=z; put(&w,0,bx|by<<5|__builtin_ctz(A)<<10); r=close_(w,dep-1); nP=V_; } if(!r)cutback(m); } } nP=U; return r; }
static int known(const Lz*z,const St*S){ for(int v=1;v<=S->n;v++)if(S->lab[v]&&!(z->L[S->lab[v]]>>v&1))return 0; return 1; }
static int degree(const Lz*z,int x){ int l=0; for(int d=4;d<8;d++)if(z->L[d]>>x&1)l=d; return l; }
static V priceK(const Lz*z,int v,int u,u32*key){ int h=degree(z,v),x=u,i5=0,st=(z->cnt[4]<ND[4])|(z->cnt[7]<ND[7])<<1,ty=v==1?0:v<=RH+1?1:2; u32 k=0; NEED(h&&(z->G[h]>>v&1),"star not complete");
  for(int i=0;i<h;i++){ int l=degree(z,x); k|=(u32)l<<3*i; i5=i5*5+(l?l-3:0); NEED(x,"star"); x=next_(z,v,x); } NEED(!x||x==u,"star"); for(int i=h;i<7;i++)k|=(k>>3*(i-h)&7)<<3*i; *key=k|(u32)(h-4)<<21|(u32)ty<<23|(u32)st<<25; return W5[st][ty][h][i5]; }
/* parts of the set of the side a b that contain its hole and have one exit: the one that leaves the fewest third vertices that the tree does not have */
static u32 bestcut(const Lz*z,const St*S,int hx,int a,int b,u32 tk,u32*A){ Lz y1=look(z); Cs cl=clos(&y1,1); u32 H0=hsetP(z,1u<<a|1u<<b),hs[14],best=0; int nh=S->nh; for(int i=0;i<nh;i++){ hs[i]=0; for(int j=0;j<S->hs[i].l;j++)hs[i]|=1u<<S->hs[i].v[j]; } *A=filt(&y1,&cl,a,b); if(!(*A&~tk))return 0; int be=pop(*A&~tk);
  for(u32 W=hs[hx];W;W&=W-1){ u32 w=W&-W,P=hs[hx]; for(int ch=1;ch;){ ch=0; for(int i=0;i<nh;i++)if(!(hs[i]&~H0)&&(hs[i]&P&~w)&&(hs[i]&~P)){P|=hs[i];ch=1;} } if(P==(H0&z->u&~z->C)||P==H0)continue; u32 ex=exits(&y1,H0,P); if(ex&&!one(ex))continue; Lz y2=y1; splitH(&y2,P); int n=pop(filt(&y2,&cl,a,b)&~tk); if(n<be){be=n;best=P;} } return best; }

/* ---------- the tokens of the units ---------- */
enum{ THIRD=0,FIX=1,BANK=2,END=3,REFS=8,REFC=9,REFH=10 };
typedef struct{ u8 op,x,y; u32 r; } Tk; static struct{ Tk*o; int n; }*un; static struct{ int n; const u8*b[16]; int l[16]; }*ct; static int nct,cct; static struct{ const u8*g; u8 F[64]; int col; }*mp; static int nmp,cmp_;
static void parse(int nu){ un=calloc(nu,sizeof*un); nct=nmp=0; for(int i=0;i<nu;i++){ const u8*z=done[i].Z.b; size_t q=2+z[1]+3; int ns=rd2(z+q); const u8*st=z+q+2; q+=2+4*ns; int nc=rd2(z+q),nf=rd2(z+q+2)|rd2(z+q+4)<<16,nt=rd2(z+q+6)|rd2(z+q+8)<<16,is=0,ic=nct,ih=nmp; q+=10; Tk*o=un[i].o=malloc((nt+1)*sizeof(Tk)); un[i].n=nt;
    for(int j=0;j<nt;j++,o++){ int x=z[q++]; memset(o,0,sizeof*o); if(x<32){o->op=FIX;o->x=x;} else if(x>=128){o->op=BANK;o->x=x-128;o->y=z[q++];} else if(x>=64){o->op=THIRD;o->x=(x-64)/16;o->y=x%16;} else if(x==32)o->op=END; else if(x==33){o->op=REFH;o->r=ih++;} else if(x==34){o->op=REFS;o->r=rd2(st+4*is+2);is++;} else if(x==36){o->op=REFC;o->r=ic++;} else{int t=rd2(z+q);q+=2;o->op=t&7;o->x=t>>3&31;o->y=t>>8;} }
    u8 prev[64]={0}; int CB=(N+3)/4,FB=(N*(N-1)/2+7)/8; for(int j=0;j<nf;j++){ if(nmp==cmp_){cmp_=cmp_*2+256;mp=realloc(mp,cmp_*sizeof*mp);} mp[nmp].g=z+q; mp[nmp].col=z[q]==3; if(z[q]==3){ q+=1+CB; for(int h=0;h<FB;h++)prev[h]^=z[q+h]; memcpy(mp[nmp].F,prev,FB); q+=FB; } else q+=N+3; nmp++; }
    for(int j=0;j<nc;j++){ if(nct==cct){cct=cct*2+256;ct=realloc(ct,cct*sizeof*ct);} int n=ct[nct].n=z[q++]; NEED(n<=16,"cut"); for(int h=0;h<n;h++){ct[nct].l[h]=rd2(z+q);ct[nct].b[h]=z+q+2;q+=2+rd2(z+q);} nct++; } } }

/* ---------- the paths; on = 0: the kernel has closed this part already, the tokens are only read ---------- */
static void gen(int u,int*p,const St*S,Lz z,int on);
static void gen_(int u,int*p,const St*S,Lz z,int on){ NEED(*p<un[u].n,"tokens"); Tk k=un[u].o[(*p)++]; if(k.op==REFS){ int q=0; gen(k.r,&q,S,z,on); NEED(q==un[k.r].n,"unit not used up"); return; }
  if(on&&dead_(&z)){ out_(6,0,0); on=0; }
  if(k.op==REFC||k.op==REFH){ if(!on)return; for(int e=0;e<3&&!known(&z,S);e++){ put(&z,0,0); if(dead_(&z))break; } if(dead_(&z)){out_(6,0,0);return;} int w=k.op==REFC&&ct[k.r].n==1&&ct[k.r].l[0]&&(ct[k.r].b[0][0]&7)==7; out_(k.op==REFH?5:w?3:4,k.r,0); for(int q=1;q<=S->n;q++)if(!S->lab[q]&&(labs_(&z)>>q&1))ln[nln-1].ex|=1u<<q; return; }
  int x=k.x,y=k.y; St K=*S;
  if(k.op==BANK){ int f,nb=nB; V q=slack(S,x,y,&f); for(int l=0;l<4;l++)K.b.a[l]+=q.a[l]; K.mk[x]=1; int ov=over(&K.b);
    if(on){ for(int e=0;e<3&&!(labs_(&z)>>x&1);e++)put(&z,0,0); if(dead_(&z)){out_(6,0,0);on=0;} }
    if(on){ u32 key; V r=priceK(&z,x,y,&key); for(int e=0;e<2;e++){ int worse=0,bet=0; for(int l=0;l<4;l++)worse|=r.a[l]<q.a[l]; if(!worse)break; Lz y2=look(&z); clos(&y2,1);recount(&y2); u32 k2; V r2=priceK(&y2,x,y,&k2); for(int l=0;l<4;l++)bet|=r2.a[l]>r.a[l]; if(!bet)break; put(&z,0,0); r=r2;key=k2; } NEED(nB<256,"stars"); B_[nB].k0=x|y<<5;B_[nB].key=key;B_[nB++].p=r; }
    if(!ov)gen(u,p,&K,z,on); else if(on){ int co=-1; for(int e=0;e<3;e++){ ll s[4]={0}; for(int i=0;i<nB;i++)for(int l=0;l<4;l++)s[l]+=B_[i].p.a[l]; for(int l=0;l<4;l++)if(s[l]>BB[l]&&co<0)co=l; if(co>=0)break; put(&z,0,0); if(dead_(&z))break; for(int i=0;i<nB;i++)B_[i].p=priceK(&z,B_[i].k0&31,B_[i].k0>>5,&B_[i].key); }
      if(co>=0)out_(2,0,co); else{ NEED(dead_(&z),"open: price"); out_(6,0,0); } } nB=nb; return; }
  if(k.op==FIX){ int h=0,c=opts(S,x,&h); if(!c){ if(on)NEED(close_(z,2),"open: degree"); return; } int lo=S->dg[x]>4?S->dg[x]:4; if(!on){ for(int d=lo;d<8;d++)if(S->q[d]){ K=*S; setlab(&K,x,d); gen(u,p,&K,z,0); } return; }
    Lz y1=look(&z); Cs cl=clos(&y1,0); int m=0,tr=0; for(int d=4;d<8;d++)if(cl.op[d]>>x&1)m|=1<<d; if(degree(&y1,x))m=1<<degree(&y1,x); for(int d=lo;d<8;d++)if(S->q[d])tr|=1<<d; if(!m){ NEED(close_(z,1),"open: no degree"); on=0; } int forced=m&&!(m&(m-1)),V_=nP;
    for(int d=4;d<8;d++){ int a=m>>d&1,b=tr>>d&1; if(b){ K=*S; setlab(&K,x,d); if(!a||!on)gen(u,p,&K,z,0); else if(forced)gen(u,p,&K,z,1); else{ Lz y2=z; put(&y2,1|x<<1|d<<8,0); gen(u,p,&K,y2,1); nP=V_; } } else if(a&&on){ Lz y2=z; if(!forced)put(&y2,1|x<<1|d<<8,0); NEED(close_(y2,3),"open: more degrees"); nP=V_; } } return; }
  if(k.op==THIRD){ const Hole*H_=&S->hs[x]; int L=H_->l,a=H_->v[y%L],b=H_->v[(y+1)%L],V_=nP; u32 tk=0,A=0,ev=0; for(int j=L==3?2:1;j<L;j++)if(child(S,x,y,j,&K))tk|=1u<<K.t[a][b];
    if(on){ for(int e=0;e<3;e++){ u32 A1; u32 P=bestcut(&z,S,x,a,b,tk,&A1); if(!P)break; Lz y2=look(&z); splitH(&y2,P); Cs c2=clos(&y2,1); if((filt(&y2,&c2,a,b)&~tk)&&e<2&&bestcut(&y2,S,x,a,b,tk,&A1)){put(&z,P,0);continue;} ev=P; break; } Lz y1=look(&z); if(ev)splitH(&y1,ev); Cs cl=clos(&y1,1); A=filt(&y1,&cl,a,b); V_=nP; }
    if(on&&!A){ put(&z,ev,a|b<<5); out_(0,0,0); on=0; }
    /* the children come in the order of the tree, the paths are wanted in the order of the third vertices */
    int m0=nln,np=0; struct{ int c,a,b; } pt[34]; for(int j=L==3?2:1;j<L;j++)if(child(S,x,y,j,&K)){ int c=K.t[a][b]; if(on&&(A>>c&1)){ Lz y2=z; put(&y2,ev,a|b<<5|c<<10); pt[np].c=c;pt[np].a=nln; gen(u,p,&K,y2,1); pt[np++].b=nln; nP=V_; } else gen(u,p,&K,z,0); }
    if(!on)return; for(u32 X=A&~tk;X;X&=X-1){ int c=__builtin_ctz(X); Lz y2=z; put(&y2,ev,a|b<<5|c<<10); pt[np].c=c;pt[np].a=nln; NEED(close_(y2,3),"open: more vertices"); pt[np++].b=nln; nP=V_; }
    int so=1; for(int i=1;i<np;i++)so&=pt[i-1].c<pt[i].c; if(so)return; int n=nln-m0,w=0; La*t=malloc((n+1)*sizeof(La)); for(int c=1;c<=N;c++)for(int i=0;i<np;i++)if(pt[i].c==c){ memcpy(t+w,ln+pt[i].a,(pt[i].b-pt[i].a)*sizeof(La)); w+=pt[i].b-pt[i].a; } NEED(w==n,"order"); memcpy(ln+m0,t,n*sizeof(La)); free(t); return; }
  if(on)NEED(close_(z,2),"open: end"); }
static void gen(int u,int*p,const St*S,Lz z,int on){ int U=nP; gen_(u,p,S,z,on); nP=U; }

/* ---------- the stars ---------- */
static int same(const Sb*a,const Sb*b){ return a->k0==b->k0&&a->key==b->key; }
static int common(const La*l,const La*q){ int a=0; while(a<l->nb&&a<q->nb&&same(l->b+a,q->b+a))a++; return a; }
static int cap(int x){ return x<32767?x:32767; }
/* the word of a star gets its final form: a closed star starts at the neighbour with the smallest word; an open one at the neighbour without a triangle before it */
static void words(void){ for(int i=0;i<nln;i++){ La*l=ln+i; if(!l->nb)continue; Lz z=Z0; for(int j=0;j<l->ns;j++)run(&z,l->s[j]); for(int j=0;j<l->nb;j++){ Sb*b=l->b+j; int v=b->k0&31,x=b->k0>>5,h=4+(b->key>>21&3),u=x,nb[8],d[8]; for(int k=0;k<h;k++){NEED(x,"star");nb[k]=x;d[k]=b->key>>3*k&7;x=next_(&z,v,x);} NEED(!x||x==u,"star"); u32 top=b->key>>21<<21;
      { u32 k=b->key&((1u<<3*h)-1); if(x)for(int c=h;c<7;c++)k|=(k>>3*(c-h)&7)<<3*c; b->key=top|k; } if(z.t[v]&~z.q[v])continue; NEED(x,"star");
      int o=0,bi=0,i5=0; u32 bk=~0u; for(int k=0;k<h;k++)if(nb[k]<nb[o])o=k; for(int m=0;m<h;m++){ int e=(o+m)%h; u32 k=0; for(int c=0;c<7;c++)k|=(u32)d[(e+c)%h]<<3*c; if(k<bk){bk=k;bi=e;} } b->key=top|bk; for(int c=0;c<h;c++){int q=bk>>3*c&7;i5=i5*5+(q?q-3:0);} b->k0=v|nb[bi]<<5; b->p=W5[top>>25][top>>23&3][h][i5]; } } }
static void sort64(u64*a,u64*t,int n){ if(n<2)return; int m=n/2,i=0,j=m,k=0; sort64(a,t,m);sort64(a+m,t,n-m); while(i<m||j<n)t[k++]=j>=n||(i<m&&a[i]<=a[j])?a[i++]:a[j++]; memcpy(a,t,n*8); }
/* a star (shared by the paths a .. b) goes if the sums of all its paths stay above the budget; paths that are not closed by prices keep only what the next paths share */
static void trim(void){ int n=nln,cn=0,nn=0; struct Nd{ int a,b; V p; int on; }*nd=0; int**id=malloc((n+1)*sizeof*id); ll*sl=calloc(n+1,8); for(int i=0;i<n;i++){ La*l=ln+i; int a=i?common(l,l-1):0; id[i]=malloc((l->nb+1)*sizeof(int)); for(int k=0;k<a;k++){id[i][k]=id[i-1][k];nd[id[i][k]].b=i;} for(int k=a;k<l->nb;k++){ if(nn==cn){cn=cn*2+1024;nd=realloc(nd,cn*sizeof*nd);} nd[nn].a=nd[nn].b=i;nd[nn].p=l->b[k].p;nd[nn].on=1;id[i][k]=nn++; }
    if(l->kind==2){ for(int k=0;k<l->nb;k++)sl[i]+=cap(l->b[k].p.a[l->co]); sl[i]-=BB[l->co]+1; NEED(sl[i]>=0,"price"); } }
  u64*o=malloc((nn+1)*8),*t=malloc((nn+1)*8); for(int i=0;i<nn;i++){int m=0;for(int l=0;l<4;l++)if(nd[i].p.a[l]>m)m=nd[i].p.a[l];o[i]=(u64)m<<32|i;} sort64(o,t,nn);
  for(int k=0;k<nn;k++){ struct Nd*q=nd+(u32)o[k]; int ok=1; for(int i=q->a;ok&&i<=q->b;i++)if(ln[i].kind==2&&sl[i]<cap(q->p.a[ln[i].co]))ok=0; if(!ok)continue; q->on=0; for(int i=q->a;i<=q->b;i++)if(ln[i].kind==2)sl[i]-=cap(q->p.a[ln[i].co]); }
  for(int i=0;i<n;i++){ La*l=ln+i; int m=0; for(int k=0;k<l->nb;k++)if(nd[id[i][k]].on)l->b[m++]=l->b[k]; l->nb=m; free(id[i]); } int need=0; for(int i=n;i--;){ La*l=ln+i; if(l->kind!=2){ int a=i+1<n?common(l,l+1):0; l->nb=a<need?a:need; } need=l->nb; } free(o);free(t);free(nd);free(id);free(sl); }
static u32*dK; static int ndK;
static void dictionary(void){ size_t n=0,k=0; for(int i=0;i<nln;i++)n+=ln[i].nb; u64*a=malloc(n*8+8),*t=malloc(n*8+8); for(int i=0;i<nln;i++)for(int j=0;j<ln[i].nb;j++)if(!i||j>=common(ln+i,ln+i-1))a[k++]=ln[i].b[j].key; sort64(a,t,k); dK=realloc(dK,(k+1)*4); ndK=0; for(size_t i=0;i<k;i++)if(!i||a[i]!=a[i-1])dK[ndK++]=a[i]; free(a);free(t); }

/* ---------- the texts ---------- */
static void say(Bf*b,const char*s){ size_t n=0; while(s[n])n++; bp(b,s,n); } static void sayn(Bf*b,u64 v){ char s[24]; int n=0; do{s[n++]='0'+v%10;v/=10;}while(v); while(n--)b1(b,s[n]); }
static void list(Bf*g,const char*n,const u32*a,int k){ say(g,"def ");say(g,n);say(g," : List Nat := ["); for(int i=0;i<k;i++){if(i)b1(g,',');sayn(g,a[i]);} say(g,"]\n"); }
static void first(Bf*g){ static const char*pn[5]={"p00","p01","p02","p03","p04"}; list(g,"q0",Z0.q,32);list(g,"t0",Z0.t,32); for(int b=0;b<5;b++)list(g,pn[b],Z0.P[b],32); u32 g0[9],c[4],x[3]={Z0.u,Z0.s[0],Z0.C}; memcpy(g0,Z0.G,36);g0[0]=0xfffffffe;list(g,"g0",g0,9);list(g,"l0",Z0.L+4,4); for(int d=0;d<4;d++)c[d]=Z0.cnt[d+4]; list(g,"n0",c,4);list(g,"x0",x,3); for(int d=0;d<4;d++)c[d]=ND[d+4]; list(g,"nd0",c,4);
  say(g,"def rs0 : Nat := ");sayn(g,(1u<<(RH+2))-4); for(int d=0;d<4;d++)c[d]=BB[d]; say(g,"\n");list(g,"bs0",c,4); say(g,"def all0 : Nat := ");sayn(g,NM);say(g,"\ndef lab0 : Nat := ");sayn(g,N+1);say(g,"\n"); }
/* the ends that are closed one by one: number of parts (5: a small PACK with its four numbers; 200, 201: finished maps), lengths; the bytes */
static void ends(const La*l,Bf*EL,Bf*ED){
#define PUT(p,n) do{ int n_=(n); NEED(n_<65536,"cut length"); le(EL,n_,2); bp(ED,p,n_); }while(0)
  if(l->kind!=5){ int n=ct[l->ref].n; const u8*b=ct[l->ref].b[0]; int m=ct[l->ref].l[0]; if(n==1&&m&&!(b[0]&7)){ u32 nf=vget(b,m,3,6),nr=vget(b,m,9,8),sum=0; u64 M=(u64)vget(b,m,17,32),z=(u64)vget(b,m,49,64); u8 R[800],t[8]; int k=0; for(u32 i=0;i<nr;i++){u32 e=vget(b,m,113+10*nf+24*i,24);sum+=e>>12;R[k++]=e;R[k++]=e>>8;R[k++]=e>>16;} while(k&&!R[k-1])k--;
        if(sum<=127&&3*M<=127){ u8 nine=9; b1(EL,5); PUT(&nine,1); t[0]=nr;PUT(t,nr>0); PUT(R,k); t[0]=M;PUT(t,M>0); for(k=0;z;z>>=8)t[k++]=z; PUT(t,k); return; } } b1(EL,n); for(int i=0;i<n;i++)PUT(ct[l->ref].b[i],ct[l->ref].l[i]); return; }
  const u8*g=mp[l->ref].g; if(!mp[l->ref].col){ b1(EL,201); PUT(g,N+3); return; } b1(EL,200); u8 C[40]={0}; for(int x=0;x<N;x++)C[x+1]=g[1+x/4]>>2*(x%4)&3; PUT(C,N+2); PUT(mp[l->ref].F,(N*(N-1)/2+7)/8);
#undef PUT
}
/* the letters of a star that are not used although the last state of the path knows them; checks that the word is found again from the rest */
static int hidden(const Lz*z,const Sb*b){ int v=b->k0&31,h=4+(b->key>>21&3),m=0,u=b->k0>>5,w[8],n[8],bi=0,r=0; u32 D=z->t[v]&~z->q[v],K=0; int cl_=!D; if(!D)D=z->t[v]; int x=__builtin_ctz(D),x0=x; while(x!=u){x=next_(z,v,x);NEED(x&&++r<=8,"turn");} NEED(!r||cl_,"open star"); x=x0; for(int i=0;i<h;i++){ int d0=degree(z,x),k=b->key>>3*((i-r+h)%h)&7; if(k!=d0){NEED(!k,"hidden");m|=1<<i;} w[i]=k;n[i]=x;x=next_(z,v,x); }
  if(!cl_)for(int i=0;i<h;i++)K|=(u32)w[i]<<3*i; else{ K=~0u; for(int i=0;i<h;i++){u32 k=0;for(int c=0;c<7;c++)k|=(u32)w[(i+c)%h]<<3*c;if(k<K){K=k;bi=i;}} } NEED(K==(b->key&((1u<<21)-1))&&n[bi]==u,"word of a star"); return m; }
/* a*b + c with a single rounding, by operations with doubles only (Boldo and Melquiond) */
#ifdef __clang__
#pragma STDC FP_CONTRACT OFF
#endif
static void two(double a,double b,double*h,double*l){ volatile double s=a+b,z=s-a,x=s-z; *h=s; *l=(a-x)+(b-z); }
static double fma_(double a,double b,double c){ volatile double p=134217729.0*a,q=134217729.0*b,u=a*b; double ah=p-(p-a),al=a-ah,bh=q-(q-b),bl=b-bh; volatile double e1=ah*bh-u,e2=e1+ah*bl,e3=e2+al*bh; double ul=al*bl+e3,th,tl,vh,vl,zh,zl; two(c,ul,&th,&tl); two(u,th,&vh,&vl); two(tl,vl,&zh,&zl);
  if(zl!=0){ ll m; memcpy(&m,&zh,8); if(!(m&1)){ m+=(zl>0)==(zh>0)?1:-1; memcpy(&zh,&m,8); } } return vh+zh; }
/* after which slots the paths that agree so far are written out again: the cheapest choice for the measured times of the kernel (in ms; the order of the roundings is fixed) */
static int cuts_(int n,const int*e,int S,int*cu){ ll h[70]={0},Ln[70]; double best[70]; int fr[70],k=0; ll s=1; for(int i=1;i<n;i++)h[(e[i]<S?e[i]:S)+1]++; for(int c=0;c<=S;c++){s+=h[c];Ln[c]=s;} best[0]=0; for(int c=1;c<=S;c++){ best[c]=1e18; double L=Ln[c],x=fma_(1.9e-3,L,6.0),y=fma_(7.3e-3,L,26.0); for(int b=0;b<c;b++){ double v=fma_(c-b,x,best[b])+(b?y:0); if(v<best[c]){best[c]=v;fr[c]=b;} } } int t[70]; for(int c=S;c;c=fr[c])t[k++]=c; for(int i=0;i<k;i++)cu[i]=t[k-1-i]; return k; }
static void block(int i0,int n,int first_,int last,Bf*o){ Bf A[16]; memset(A,0,sizeof A); enum{H,PO,NW,KD,FL,XX,YY,CC,EV,SP,SM,SV,JS,EL,ED,SZ}; int*e=malloc((n+1)*sizeof(int)),S=0,cu[70]; for(int i=0;i<n;i++){ const La*l=ln+i0+i,*q=l-1; int a=0; if(i)while(a<l->ns&&a<q->ns&&l->s[a].e==q->s[a].e&&l->s[a].t==q->s[a].t)a++; e[i]=a; if(l->ns>S)S=l->ns; }
  le(&A[H],n,4);b1(&A[H],last|first_<<1); int nc=cuts_(n,e,S,cu); b1(&A[H],nc); for(int i=0;i<nc;i++)b1(&A[H],cu[i]);
  for(int i=0;i<n;i++){ const La*l=ln+i0+i,*q=i?l-1:0; int single=l->kind>=3&&l->kind<=5; b1(&A[PO],q?q->ns-e[i]:0);b1(&A[NW],l->ns-e[i]);b1(&A[KD],l->co|single<<2);
    for(int s=e[i];s<l->ns;s++){ Sl t=l->s[s]; int x=t.t&31,y=t.t>>5&31,c=t.t>>10&31,f=0; if(q&&s==e[i]&&s<q->ns&&(q->s[s].t&1023)==(t.t&1023)&&q->s[s].e==t.e&&t.t)f=1; else if(!t.t)f=2; else{ int j=s-1; while(j>=0&&!(l->s[j].t>>10&31))j--; if(j>=0){int a=l->s[j].t&31,b=l->s[j].t>>5&31,d=l->s[j].t>>10&31;if(x==d&&y==b)f=3;else if(x==a&&y==d)f=4;else if(x==b&&y==a)f=5;} }
      int ne=t.e&&f!=1; b1(&A[FL],f|ne<<3); if(ne)le(&A[EV],t.e,4); if(!f){b1(&A[XX],x);b1(&A[YY],y);} if(f!=2)b1(&A[CC],c); }
    int a=q?common(l,q):0; b1(&A[SP],q?q->nb-a:0);b1(&A[SM],l->nb-a); if(a<l->nb){ Lz z=Z0; for(int s=0;s<l->ns;s++)run(&z,l->s[s]); for(int k=a;k<l->nb;k++){b1(&A[SZ],hidden(&z,l->b+k));b1(&A[SV],(l->b[k].k0&31)|(l->b[k].key>>25&3)<<5);} } if(single){le(&A[JS],l->ex,4);ends(l,&A[EL],&A[ED]);} }
  Bf all={0,0,0}; for(int i=0;i<16;i++){le(&all,A[i].n,4);bp(&all,A[i].b,A[i].n);free(A[i].b);} b64(o,&all); free(all.b);free(e); }
/* the time of an end that is closed alone, in ms (doubles: they are only added, in a fixed order, so the sums are the same everywhere) */
static double alone(const La*l){ static const double t[8]={7,20,48,22.5,50,20,47,7}; if(l->kind<3||l->kind>5)return 0; if(l->kind==5)return .8; return t[ct[l->ref].l[0]?ct[l->ref].b[0][0]&7:0]; }
static ll nkind[8],nstep; static int longest; /* for the report: paths by kind, slots that are not shared with the path before, longest path */
/* one root: number of blocks, number of words; the text of the first state (length, bytes), the words, the blocks */
static void lanes(const Cl*C,const St*S,int nu,Bf*o){ NM=(u32)((1ull<<(N+1))-2); for(int d=0;d<9;d++)ND[d]=d>=4&&d<8?C->T[d]:0; parse(nu); Lz z; memset(&z,0,sizeof z); z.G[0]=~0u; for(int a=1;a<=S->n;a++){ z.u|=1u<<a; z.L[S->lab[a]]|=1u<<a; for(int k=1;k<=S->dg[a];k++)z.G[k]|=1u<<a; for(int b=1;b<=S->n;b++)if(S->t[a][b]){ z.q[a]|=1u<<b;z.t[b]|=1u<<a; for(int i=0;i<5;i++)if(S->t[a][b]>>i&1)z.P[i][b]|=1u<<a; } } z.C=2; z.s[0]=z.u&~2u; recount(&z); Z0=z;
  nln=nP=nB=0; int q=0; gen(nu-1,&q,S,z,1); NEED(q==un[nu-1].n,"root not used up"); for(int i=0;i<nln;i++){ La*l=ln+i; int a=0; if(i)while(a<l->ns&&a<l[-1].ns&&l->s[a].e==l[-1].s[a].e&&l->s[a].t==l[-1].s[a].t)a++; nstep+=l->ns-a; nkind[l->kind]++; if(l->ns>longest)longest=l->ns; } words(); trim(); dictionary(); size_t at=o->n; int nb=0; le(o,0,4);le(o,ndK,4); Bf t={0,0,0}; first(&t); le(o,t.n,4);bp(o,t.b,t.n); t.n=0; u32 x=0; for(int i=0;i<ndK;i++){u32 d=dK[i]-x;x=dK[i];while(d>127){b1(&t,128|(d&127));d>>=7;}b1(&t,d);} b64(o,&t); free(t.b);
  for(int k=0;;nb++){ int m=0,M=0; double sg=0; ll en=0; while(m<8192&&k+m<nln){ const La*l=ln+k+m; en+=l->nb-(m?common(l,l-1):0); if(l->nb>M)M=l->nb; sg+=alone(l); if(en+2*M>16384||(m&&sg>2500))break; m++; } NEED(m>1||k+m==nln,"block"); block(k,m,!k,k+m==nln,o); if(k+m==nln){nb++;break;} k+=m-1; } for(int i=0;i<4;i++)o->b[at+i]=nb>>8*i; cutback(0); for(int i=0;i<nu;i++)free(un[i].o); free(un); }
