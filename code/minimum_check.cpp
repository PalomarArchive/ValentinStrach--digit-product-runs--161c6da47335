// Separate exhaustive check that uses neither Theorem 5 nor Lemma 3 of the note: for EVERY possible
// product p (7-smooth, p <= 9^m) it finds all n with at most m digits such that n, n+p, ..., n+(L-1)p
// all have digit product p. Meet in the middle on the digits of n, with the exact exponents of
// 2, 3, 5 and 7 of every term (no hashing).
// Build: g++ -O3 -march=native -o minimum_check minimum_check.cpp
// Usage: ./minimum_check L m [part nb]   one line "length n p" per start on stdout, summary on stderr.
#include <cstdio>
#include <cstdlib>
#include <vector>
#include <algorithm>
using namespace std;
typedef long long ll; typedef unsigned __int128 K; typedef __int128 LL;
int L,m,h; const int F[4]={2,3,5,7};
int X[10][4]; ll p,p9[40]; int pd[40],cible[4];
struct E{K r,k; ll lo; bool operator<(const E&b)const{return r!=b.r?r<b.r:k<b.k;}};
vector<E> bas; ll nb_trouves=0,mini_=0;
struct T{int r[8],e[8][4];ll q[8];};
ll P(LL n){ll x=1;while(n){int c=n%10;if(!c)return 0;x*=c;n/=10;}return x;}
K cle(const T&x,bool comp){K k=0;for(int i=0;i<L;i++)for(int f=0;f<4;f++)k=(k<<6)|(K)(comp?cible[f]-x.e[i][f]:x.e[i][f]);return k;}
void dbas(int j,ll lo,ll p10,const T&x){
  if(j==h){K r=0;for(int i=0;i<L;i++)r=r*16+x.r[i];bas.push_back({r,cle(x,false),lo});return;}
  for(int d=1;d<10;d++){T y;bool ok=true;
    for(int i=0;i<L;i++){int s=d+x.r[i]+i*pd[j],c=s%10;if(!c||x.q[i]%c){ok=false;break;}
      y.r[i]=s/10;y.q[i]=x.q[i]/c;for(int f=0;f<4;f++)y.e[i][f]=x.e[i][f]+X[c][f];
      if(y.q[i]>p9[m+1-1-j]){ok=false;break;}}
    if(ok)dbas(j+1,lo+d*p10,p10*10,y);}
}
vector<E>::iterator deb,fin_; ll p10h;
void dhaut(int j,ll hi,ll p10,const T&x,const bool*nul){
  if(j==m+1){for(int i=0;i<L;i++)if(x.r[i]||x.q[i]>p9[h])return;
    K c=cle(x,true);for(auto it=lower_bound(deb,fin_,c,[](const E&e,const K&z){return e.k<z;});it!=fin_&&it->k==c;++it){
      ll n=hi*p10h+it->lo;bool ok=true;for(int i=0;i<L;i++)if(P((LL)n+(LL)i*p)!=p)ok=false;
      if(!ok)continue;int l=L;while(P((LL)n+(LL)l*p)==p)l++;
      nb_trouves++;if(!mini_||n<mini_)mini_=n;if(nb_trouves<=20||L>4)printf("%d %lld %lld\n",l,n,p),fflush(stdout);}
    return;}
  for(int d=0;d<10;d++){if(j==m&&d)break;T y;bool ok=true,n2[8];
    for(int i=0;i<L;i++){int s=d+x.r[i]+i*pd[j],c=s%10;y.r[i]=s/10;
      if(!c){n2[i]=true;y.q[i]=x.q[i];for(int f=0;f<4;f++)y.e[i][f]=x.e[i][f];}
      else{if(nul[i]||x.q[i]%c){ok=false;break;}n2[i]=false;y.q[i]=x.q[i]/c;for(int f=0;f<4;f++)y.e[i][f]=x.e[i][f]+X[c][f];}
      if(y.q[i]>p9[h+m-j]){ok=false;break;}}
    if(ok)dhaut(j+1,hi+d*p10,p10*10,y,n2);}
}
int main(int c,char**a){L=atoi(a[1]);m=atoi(a[2]);int part=c>3?atoi(a[3]):0,nb=c>4?atoi(a[4]):1;h=(m+1)/2;
  for(int d=1;d<10;d++)for(int f=0;f<4;f++){int x=d;while(x%F[f]==0){x/=F[f];X[d][f]++;}}
  p9[0]=1;for(int i=1;i<20;i++)p9[i]=p9[i-1]*9;for(int i=20;i<40;i++)p9[i]=p9[19];
  p10h=1;for(int i=0;i<h;i++)p10h*=10;
  vector<ll> ps;ll M=p9[m];for(ll x=1;x<=M;x*=2)for(ll y=x;y<=M;y*=3)for(ll z=y;z<=M;z*=5)for(ll w=z;w<=M;w*=7)ps.push_back(w);
  sort(ps.begin(),ps.end());
  for(size_t q=0;q<ps.size();q++){if((int)(q%nb)!=part)continue;p=ps[q];ll x=p;for(int j=0;j<40;j++){pd[j]=x%10;x/=10;}
    x=p;for(int f=0;f<4;f++){cible[f]=0;while(x%F[f]==0){x/=F[f];cible[f]++;}}
    T z={};for(int i=0;i<L;i++)z.q[i]=p;bas.clear();dbas(0,0,1,z);sort(bas.begin(),bas.end());
    for(auto it=bas.begin();it!=bas.end();){auto e=it;while(e!=bas.end()&&e->r==it->r)++e;deb=it;fin_=e;
      T y=z;K r=it->r;for(int i=L-1;i>=0;i--){y.r[i]=(int)(r&15);r>>=4;}bool nul[8]={0};dhaut(h,0,1,y,nul);it=e;}
  }
  fprintf(stderr,"L=%d n < 10^%d part %d/%d products=%zu found=%lld least=%lld done\n",L,m,part,nb,ps.size(),nb_trouves,mini_);
}
