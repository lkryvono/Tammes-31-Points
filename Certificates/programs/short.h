/* short.h : the short form of a cut: all numbers of the usual list in one number (Tammes/LateCut.lean, N<N>/B/Late.lean); plain C, for the converter and for the packer
   bits 0-2: 0 PACK, 1 / 2 ANGLE, 3 / 4 JOINT, 5 / 6 ANGLE for a finished triangulation (grid 16 / 32) */
#include <string.h>
typedef unsigned char u8_; typedef unsigned long long U64; typedef unsigned __int128 U128;
static U128 sg_(const u8_*b,int l,long p,int n){ U128 r=0; for(int i=0;i<n;){ long k=(p+i)>>3; int o=(p+i)&7,m=8-o<n-i?8-o:n-i; U128 c=k<l?(b[k]>>o)&((1u<<m)-1):0; r|=c<<i; i+=m; } return r; }
static void sp_(u8_*b,long p,int n,U128 v){ while(n>0){ long i=p>>3; int o=p&7,m=8-o<n?8-o:n; b[i]|=(u8_)((unsigned)(v&((1u<<m)-1))<<o); v>>=m;p+=m;n-=m; } }
#define SHB 4096
#define L42 (1LL<<42)
/* the short form of a list of nd numbers d[i] with dl[i] bytes; the number of bits, or 0 if a number has no room; *loss: how much the sum of the bounds of the faces has grown */
static long shorten(int NN,int nd,const u8_*const*d,const int*dl,u8_*x,U128*loss){ long p; int kind=(int)sg_(d[0],dl[0],0,8),nf=(int)sg_(d[1],dl[1],0,16); memset(x,0,SHB); *loss=0; if(nf>63||nf<1)return 0;
  if(kind==0){ int nr=(int)sg_(d[3],dl[3],0,16); if(nr>255||dl[5]>4||dl[6]>8)return 0; if(sg_(d[2],dl[2],10*nf,10)!=1023)return 0; sp_(x,3,6,nf);sp_(x,9,8,nr);sp_(x,17,32,sg_(d[5],dl[5],0,32));sp_(x,49,64,sg_(d[6],dl[6],0,64)); p=113; for(int i=0;i<nf;i++,p+=10)sp_(x,p,10,sg_(d[2],dl[2],10*i,10)); for(int i=0;i<nr;i++,p+=24)sp_(x,p,24,sg_(d[4],dl[4],24*i,24)); return p; }
  int R=(int)sg_(d[3],dl[3],0,16),s=(int)sg_(d[8],dl[8],0,16),fin=kind<3&&nf==2*NN-4&&R==3*NN-6&&!s&&!dl[10]&&sg_(d[9],dl[9],0,128)==(U128)1<<65&&!dl[6]; if(R>127||R<1||s>31)return 0;
#define E_(i,q,n) ((long long)sg_(d[4],dl[4],117*(i)+(q),n))
#define M_(i) ((U64)sg_(d[2],dl[2],58*(i)+10,48))
  for(int j=0;j<4&&fin;j++)if(sg_(d[7],dl[7],48*j,48)!=(U128)1<<47)fin=0;
  if(fin){ int ok=1; for(int i=1;i<=NN&&ok;i++){ long long w=(long long)sg_(d[5],dl[5],66*i,23); if(w%512||w>>9>1023||(long long)sg_(d[5],dl[5],66*i+23,43)!=L42)ok=0; }
    for(int i=0;i<R&&ok;i++)if(E_(i,0,26)||E_(i,52,1)||E_(i,79,1)||E_(i,26,26)%512||E_(i,53,26)%512||E_(i,80,26)%512||E_(i,26,26)>>9>127||E_(i,53,26)>>9>127||E_(i,80,26)>>9>127)ok=0; for(int i=0;i<nf&&ok;i++)if(M_(i)>1ULL<<46||((1ULL<<46)-M_(i))>>21>=1<<17)ok=0;
    if(ok){ sp_(x,0,3,kind+4); p=3; for(int i=1;i<=NN;i++,p+=10)sp_(x,p,10,sg_(d[5],dl[5],66*i,23)>>9); int c=65; for(int i=0;i<R;i++,p+=28){ int k=(int)E_(i,107,10),e=k-c; if(e<0||e>63)return 0; c=k; sp_(x,p,28,E_(i,26,26)>>9|E_(i,53,26)>>9<<7|E_(i,80,26)>>9<<14|E_(i,106,1)<<21|(long long)e<<22); }
      c=65; for(int i=0;i<nf;i++){ int k=(int)sg_(d[2],dl[2],58*i,10),e=k-c; if(e<0||e>63)return 0; c=k; U64 m=((1ULL<<46)-M_(i))>>21; *loss+=(1ULL<<46)-(m<<21)-M_(i); sp_(x,p+17*i,17,m); sp_(x,p+17*nf+6*i,6,e); } return p+23*nf; } }
  int n=0,u=sg_(d[6],dl[6],23,43)!=0||dl[6]?4:0; for(int i=1;i<=NN;i++)if(sg_(d[5],dl[5],66*i,66))n=i; int c=n+u; if(c>35||n<1||n>31)return 0;
  long long w[40],l[40]; int kl=63; for(int i=0;i<c;i++){ const u8_*b=i<n?d[5]:d[6]; int bl=i<n?dl[5]:dl[6]; long q=i<n?66*(i+1):66*(i-n); w[i]=(long long)sg_(b,bl,q,23); l[i]=(long long)sg_(b,bl,q+23,43)-L42; if(w[i]>16383)return 0; if(l[i]){int t=__builtin_ctzll(l[i]);if(t<kl)kl=t;} } if(kl==63)kl=0; if(kl>20)kl=20; for(int i=0;i<c;i++){ long long v=l[i]>>kl; if(v<-(1<<21)||v>=1<<21)return 0; }
  U64 B=~0ULL,T=0; for(int i=0;i<nf;i++){U64 m=M_(i);if(m<B)B=m;if(m>T)T=m;} int k=0; while((T-B+(1ULL<<k)-1)>>k>=1<<29)k++; int wd=0; for(int i=0;i<R;i++){ if(E_(i,0,26)>2047||E_(i,26,26)>8191||E_(i,53,26)>8191||E_(i,80,26)>8191)return 0; if(E_(i,0,26)>63||E_(i,26,26)>511||E_(i,53,26)>511||E_(i,80,26)>511)wd=1; } int ba=wd?11:6,bb=wd?13:9,p1=ba+bb+8,p2=2*bb+2;
  int m=kind>2?(int)sg_(d[12],dl[12],0,32):0,r=kind>2?(int)sg_(d[14],dl[14],0,16):0; if(m>65535||r>15||dl[10]>14||dl[11]>6)return 0;
  sp_(x,0,3,kind);sp_(x,3,6,nf);sp_(x,9,7,R);sp_(x,16,6,c);sp_(x,22,5,n);sp_(x,27,5,s);sp_(x,32,6,k);sp_(x,38,5,kl);sp_(x,43,4,r);sp_(x,47,16,m);sp_(x,63,1,wd);sp_(x,64,48,B);sp_(x,112,48,sg_(d[11],dl[11],0,48));sp_(x,160,107,sg_(d[10],dl[10],0,107)); for(int j=0;j<4;j++)sp_(x,272+48*j,48,sg_(d[7],dl[7],48*j,48)); p=464; int q=65;
  for(int i=0;i<R;i++){ int z=(int)E_(i,107,10),e=z-q; q=z; if(e<0||e>127)return 0; sp_(x,p+p1*i,p1,E_(i,0,26)|E_(i,26,26)<<ba|E_(i,52,1)<<(ba+bb)|(long long)e<<(ba+bb+1)); sp_(x,p+p1*R+p2*i,p2,E_(i,53,26)|E_(i,79,1)<<bb|E_(i,80,26)<<(bb+1)|E_(i,106,1)<<(2*bb+1)); } p+=(p1+p2)*R;
  q=65; for(int i=0;i<nf;i++){ int z=(int)sg_(d[2],dl[2],58*i,10),e=z-q; q=z; if(e<0||e>127)return 0; U64 v=(M_(i)-B+(1ULL<<k)-1)>>k; *loss+=B+(v<<k)-M_(i); if(B+(v<<k)>>48)return 0; sp_(x,p+19*i,19,v>>10); sp_(x,p+19*nf+10*i,10,v&1023); sp_(x,p+29*nf+7*i,7,e); } p+=36*nf;
  for(int i=0;i<c;i++,p+=14)sp_(x,p,14,w[i]); for(int i=0;i<c;i++,p+=22)sp_(x,p,22,(l[i]>>kl)+(1<<21)); for(int i=0;i<=s;i++,p+=66)sp_(x,p,66,sg_(d[9],dl[9],66*i,66)); if(kind>2){ for(int i=1;i<=n;i++,p+=16)sp_(x,p,16,sg_(d[13],dl[13],16*i,16)); for(int i=n+1;i<=NN;i++)if(sg_(d[13],dl[13],16*i,16))return 0; for(int i=0;i<r;i++,p+=32)sp_(x,p,32,sg_(d[15],dl[15],32*i,32)); }
  return p; }
/* the list behind a short form: o[i] (zeroed, SHB bytes each) with ol[i] bytes, without zeros at the end except the faces; returns the number of numbers */
static int lengthen(int NN,const u8_*x,int xl,u8_ o[16][SHB],int*ol){ for(int i=0;i<16;i++)memset(o[i],0,SHB);
#define X_(p,n) ((long long)sg_(x,xl,p,n))
  int kind=(int)X_(0,3),nd; if(kind==0){ int nf=(int)X_(3,6),nr=(int)X_(9,8); nd=7; sp_(o[1],0,8,nf);sp_(o[3],0,8,nr);sp_(o[5],0,32,X_(17,32));sp_(o[6],0,64,sg_(x,xl,49,64)); for(int i=0;i<nf;i++)sp_(o[2],10*i,10,X_(113+10*i,10)); sp_(o[2],10*nf,10,1023); for(int i=0;i<nr;i++)sp_(o[4],24*i,24,X_(113+10*nf+24*i,24)); }
  else if(kind>4){ int F=2*NN-4,E=3*NN-6; long p=3; nd=12; sp_(o[0],0,8,kind-4);sp_(o[1],0,8,F);sp_(o[3],0,8,E); for(int i=1;i<=NN;i++,p+=10)sp_(o[5],66*i,66,(U128)L42<<23|(U128)X_(p,10)<<9); int c=65; for(int i=0;i<E;i++,p+=28){ long long v=X_(p,28); c+=(int)(v>>22); sp_(o[4],117*i,117,(U128)(v&127)<<35|(U128)(v>>7&127)<<62|(U128)(v>>14&127)<<89|(U128)(v>>21&1)<<106|(U128)c<<107); }
    c=65; for(int i=0;i<F;i++){ c+=(int)X_(p+17*F+6*i,6); sp_(o[2],58*i,10,c); sp_(o[2],58*i+10,48,(1LL<<46)-(X_(p+17*i,17)<<21)); } sp_(o[2],58*F,10,1023); for(int j=0;j<4;j++)sp_(o[7],48*j,48,1LL<<47); sp_(o[9],0,66,(U128)1<<65); sp_(o[11],0,48,3LL<<42); }
  else { int nf=(int)X_(3,6),R=(int)X_(9,7),c=(int)X_(16,6),n=(int)X_(22,5),s=(int)X_(27,5),k=(int)X_(32,6),kl=(int)X_(38,5),r=(int)X_(43,4); nd=kind>2?16:12; sp_(o[0],0,8,kind);sp_(o[1],0,8,nf);sp_(o[3],0,8,R);sp_(o[8],0,8,s);sp_(o[10],0,107,sg_(x,xl,160,107));sp_(o[11],0,48,X_(112,48)); for(int j=0;j<4;j++)sp_(o[7],48*j,48,X_(272+48*j,48)); long p=464; int q=65;
    int wd=(int)X_(63,1),ba=wd?11:6,bb=wd?13:9,p1=ba+bb+8,p2=2*bb+2; long long mb=(1<<bb)-1; for(int i=0;i<R;i++){ long long v=X_(p+p1*i,p1),y=X_(p+p1*R+p2*i,p2); q+=(int)(v>>(ba+bb+1)); sp_(o[4],117*i,117,(U128)(v&((1<<ba)-1))|(U128)(v>>ba&mb)<<26|(U128)(v>>(ba+bb)&1)<<52|(U128)(y&mb)<<53|(U128)(y>>bb&1)<<79|(U128)(y>>(bb+1)&mb)<<80|(U128)(y>>(2*bb+1)&1)<<106|(U128)q<<107); } p+=(p1+p2)*R;
    q=65; for(int i=0;i<nf;i++){ q+=(int)X_(p+29*nf+7*i,7); sp_(o[2],58*i,10,q); sp_(o[2],58*i+10,48,X_(64,48)+((X_(p+19*i,19)<<10|X_(p+19*nf+10*i,10))<<k)); } sp_(o[2],58*nf,10,1023); p+=36*nf;
    for(int i=0;i<c;i++)sp_(i<n?o[5]:o[6],i<n?66*(i+1):66*(i-n),66,(U128)X_(p+14*i,14)|(U128)(L42+((X_(p+14*c+22*i,22)-(1<<21))*(1LL<<kl)))<<23); p+=36*c; for(int i=0;i<=s;i++,p+=66)sp_(o[9],66*i,66,sg_(x,xl,p,66));
    if(kind>2){ sp_(o[12],0,16,X_(47,16)); sp_(o[14],0,8,r); for(int i=1;i<=n;i++,p+=16)sp_(o[13],16*i,16,X_(p,16)); for(int i=0;i<r;i++,p+=32)sp_(o[15],32*i,32,X_(p,32)); } }
  for(int i=0;i<nd;i++){ int m=SHB; while(m&&!o[i][m-1])m--; ol[i]=m; } return nd; }
