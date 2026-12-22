// Runs n, n+p, ..., n+(L-1)p with common digit product p > 0: exhaustive search over cores (Theorem 5 of the note).
// Core (B, s): s is 7-smooth, not a multiple of 10, with t digits; B has at most t+1 digits;
// P(B + i s) = Q > 0 for i < L; v3(Q) <= v3(s) and v7(Q) <= v7(s) (used for pruning on both halves).
// Meet in the middle on the digits of B. Halves are matched on a random linear key of the exponent
// vectors: equal products always give a match, and every match is then checked with exact integers.
// Build: g++ -O3 -march=native -o cores cores.cpp
// Usage: ./cores L t [part nb]   one line "length t s B Q" per core on stdout, summary on stderr.
#include <cstdio>
#include <cstdlib>
#include <vector>
#include <algorithm>
#include <unordered_map>
#include <cstdint>
using namespace std;
typedef unsigned long long u64; typedef long long ll; typedef __int128 LL;
int L,t,m3,m7; u64 M[16],W[10]; int sd[40],V3[10]={0,0,0,1,0,0,1,0,0,2},V7[10]={0,0,0,0,0,0,0,1,0,0};
struct E{u64 r,k; ll lo; bool operator<(const E&b)const{return r!=b.r?r<b.r:k<b.k;}};
vector<E> bas; size_t nbas=0; u64 essais=0;
u64 rnd(){static u64 x=88172645463325252ULL;x^=x<<13;x^=x>>7;x^=x<<17;return x*2685821657736338717ULL;}
LL P(LL n){LL p=1;while(n){int c=n%10;if(!c)return 0;p*=c;n/=10;}return p;}
int v(LL n,int q){int k=0;while(n%q==0){n/=q;k++;}return k;}
struct T4{unsigned char r[12],a[12],b[12];};
void dbas(int j,int h,ll lo,ll p10,const T4&x,u64 k){
  if(j==h){u64 r=0;for(int i=0;i<L;i++)r=r*16+x.r[i];bas.push_back({r,k,lo});return;}
  T4 y;
  for(int d=0;d<10;d++){u64 k2=k;bool ok=true;
    for(int i=0;i<L;i++){int T=d+x.r[i]+i*sd[j],c=T%10;if(!c){ok=false;break;}
      y.r[i]=T/10;y.a[i]=x.a[i]+V3[c];y.b[i]=x.b[i]+V7[c];if(y.a[i]>m3||y.b[i]>m7){ok=false;break;}k2+=M[i]*W[c];}
    if(ok)dbas(j+1,h,lo+d*p10,p10*10,y,k2);}
}
LL S; int hh; ll p10h; vector<E>::iterator deb,fin_;
void pr(LL x){char b[48];int i=47;b[i]=0;if(!x)b[--i]='0';while(x){b[--i]='0'+(int)(x%10);x/=10;}fputs(b+i,stdout);}
void verifie(u64 k,ll hi){u64 c=0-k;essais++;
  auto it=lower_bound(deb,fin_,c,[](const E&e,u64 z){return e.k<z;});
  for(;it!=fin_&&it->k==c;++it){LL B=(LL)hi*p10h+it->lo,q=P(B);if(!q)continue;int l=1;while(P(B+l*S)==q)l++;
    if(l>=L&&v(q,3)<=m3&&v(q,7)<=m7){printf("%d %d ",l,t);pr(S);putchar(' ');pr(B);putchar(' ');pr(q);putchar('\n');fflush(stdout);}}
}
void dhaut(int j,int fin,ll hi,ll p10,const T4&x,const bool*nul,u64 k){
  if(j==fin){for(int i=0;i<L;i++)if(x.r[i])return;verifie(k,hi);return;}
  T4 y;bool n2[12];
  for(int d=0;d<10;d++){u64 k2=k;bool ok=true;
    for(int i=0;i<L;i++){int T=d+x.r[i]+i*sd[j],c=T%10;y.r[i]=T/10;y.a[i]=x.a[i];y.b[i]=x.b[i];
      if(!c)n2[i]=true;
      else{if(nul[i]){ok=false;break;}n2[i]=false;y.a[i]+=V3[c];y.b[i]+=V7[c];if(y.a[i]>m3||y.b[i]>m7){ok=false;break;}k2+=M[i]*W[c];}}
    if(ok)dhaut(j+1,fin,hi+d*p10,p10*10,y,n2,k2);}
}
int main(int c,char**a){L=atoi(a[1]);t=atoi(a[2]);int part=c>3?atoi(a[3]):0,nb=c>4?atoi(a[4]):1;
  u64 R2=rnd(),R3=rnd(),R5=rnd(),R7=rnd();
  for(int d=1;d<10;d++)W[d]=v(d,2)*R2+v(d,3)*R3+v(d,5)*R5+v(d,7)*R7;
  M[0]=0;for(int i=1;i<L;i++){M[i]=rnd()|1;M[0]-=M[i];}
  LL lo=1;for(int i=1;i<t;i++)lo*=10; vector<LL> Ss;
  for(LL x=1;x<lo*10;x*=2)for(LL y=x;y<lo*10;y*=3)for(LL z=y;z<lo*10;z*=5)for(LL w=z;w<lo*10;w*=7)if(w>=lo&&w%10)Ss.push_back(w);
  sort(Ss.begin(),Ss.end());
  for(size_t q=0;q<Ss.size();q++){if((int)(q%nb)!=part)continue;S=Ss[q];m3=v(S,3);m7=v(S,7);LL x=S;for(int j=0;j<40;j++){sd[j]=x%10;x/=10;}
    int n=t+1;hh=n/2;p10h=1;for(int i=0;i<hh;i++)p10h*=10;
    bas.clear();T4 z={};dbas(0,hh,0,1,z,0);nbas=max(nbas,bas.size());sort(bas.begin(),bas.end());
    for(auto it=bas.begin();it!=bas.end();){auto e=it;while(e!=bas.end()&&e->r==it->r)++e;deb=it;fin_=e;
      T4 y={};u64 r=it->r;for(int i=L-1;i>=0;i--){y.r[i]=r&15;r>>=4;}
      bool nul[12]={0};dhaut(hh,n,0,1,y,nul,0);it=e;}
  }
  fprintf(stderr,"L=%d t=%d part %d/%d steps=%zu max_low=%zu high=%llu done\n",L,t,part,nb,Ss.size(),nbas,essais);
}
