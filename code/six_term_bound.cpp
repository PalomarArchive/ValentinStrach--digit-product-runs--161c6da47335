// Exclusion of starts of at most D digits for runs of L terms with equal digit product.
// Written independently of reduce.cpp (Codex, PEM-six): term-to-term carry bits, an explicit
// finite list of admissible products Q, unconstrained integer weights, edge pruning, and a
// final depth-first enumeration (no unresolved step is dropped silently).
//
// A start n with D' <= D digits is   left | B (t+1 digits) | k right digits,  p = 10^k s,
// so P(B+is) = Q = 10^k s / r for i<L with r a product of m = D'-t-1 digits and 1<=k<=m.
// usage: borne L t D [s ...]     prints every surviving step and every core found
#include <bits/stdc++.h>
#include <omp.h>
using namespace std;
typedef unsigned __int128 N; typedef long long ll;
static string str(N x){string r;do r+=char('0'+(int)(x%10));while(x/=10);reverse(r.begin(),r.end());return r;}
typedef array<int,4> V4;
static const int PR[4]={2,3,5,7};
static V4 DV[10];
static V4 vals(N x){V4 v{};for(int j=0;j<4;j++)while(x%PR[j]==0)x/=PR[j],v[j]++;return v;}
static N digprod(N x){N r=1;while(x){r*=(int)(x%10);x/=10;}return r;}
struct E{int a,b,dig;array<signed char,7> d;};           // from state a (layer j) to b (layer j+1)
struct Solver{
  int L,t,D;N s;int S;vector<vector<E>> lay;vector<V4> Q;
  vector<array<ll,28>> W; ll nodes=0;vector<string> found;
  bool quota=false; ll maxnodes=0;
  static ll sc(const array<ll,28>&w,const E&e,int L){ll x=0;for(int i=0;i<L;i++)for(int p=0;p<4;p++)x+=w[4*i+p]*DV[(int)e.d[i]][p];return x;}
  void graph(){
    S=1<<(L-1);lay.assign(t+1,{});vector<char> on(S,0);on[0]=1;N q=s;
    for(int j=0;j<=t;j++,q/=10){int sj=(int)(q%10);vector<char> nx(S,0);
      for(int st=0;st<S;st++)if(on[st])for(int d=1;d<=9;d++){
        E e;e.a=st;e.dig=d;e.d.fill(0);e.d[0]=d;int cur=d,ns=0;bool ok=true;
        for(int i=1;i<L;i++){cur+=sj+((st>>(i-1))&1);if(cur>=10){cur-=10;ns|=1<<(i-1);}if(!cur){ok=false;break;}e.d[i]=cur;}
        if(!ok||(j==t&&ns))continue;e.b=ns;nx[ns]=1;lay[j].push_back(e);}
      on=nx;}
  }
  void targets(){
    set<V4> out;V4 vs=vals(s);
    set<V4> R{{V4{}}};
    for(int m=0;m<=D-t-1;m++){
      for(int k=1;k<=m;k++)for(auto&r:R){V4 q=vs;q[0]+=k;q[2]+=k;bool ok=true;for(int p=0;p<4;p++){q[p]-=r[p];if(q[p]<0)ok=false;}
        if(ok)out.insert(q);}
      set<V4> R2;for(auto&r:R)for(int d=1;d<=9;d++){V4 x=r;for(int p=0;p<4;p++)x[p]+=DV[d][p];R2.insert(x);}R=R2;}
    // crude necessary condition: a product of t+1 nonzero digits
    for(auto q:out){ if(q[1]<=2*(t+1)&&q[0]<=3*(t+1)&&q[2]+q[3]<=t+1)Q.push_back(q);}
  }
  static constexpr ll NEG=LLONG_MIN/4;
  // backward bounds
  void back(const array<ll,28>&w,vector<vector<ll>>&up,vector<vector<int>>*pick){
    up.assign(t+2,vector<ll>(S,NEG));up[t+1][0]=0;if(pick)pick->assign(t+1,vector<int>(S,-1));
    for(int j=t;j>=0;j--)for(int x=0;x<(int)lay[j].size();x++){auto&e=lay[j][x];if(up[j+1][e.b]==NEG)continue;ll v=sc(w,e,L)+up[j+1][e.b];if(v>up[j][e.a]){up[j][e.a]=v;if(pick)(*pick)[j][e.a]=x;}}
  }
  ll need(const array<ll,28>&w,V4*arg){ll T[4]={};for(int i=0;i<L;i++)for(int p=0;p<4;p++)T[p]+=w[4*i+p];ll b=LLONG_MAX;for(auto&q:Q){ll v=0;for(int p=0;p<4;p++)v+=T[p]*q[p];if(v<b){b=v;if(arg)*arg=q;}}return b;}
  // true = excluded
  bool prune(int iters){
    if(Q.empty())return true;
    array<double,28> x{};mt19937 g(5);
    // start: size weight (log of the digits), same for every term
    double lg[4]={1,1.585,2.3219,2.8074};for(int i=0;i<L;i++)for(int p=0;p<4;p++)x[4*i+p]=lg[p];
    double best=1e300;double fac=1.0;int since=0;
    for(int it=0;it<iters;it++){
      double mx=0;for(auto v:x)mx=max(mx,fabs(v));if(mx==0)return false;
      array<ll,28> w{};for(int i=0;i<4*L;i++)w[i]=llround(x[i]/mx*1000000);
      vector<vector<ll>> up;vector<vector<int>> pk;back(w,up,&pk);if(up[0][0]==NEG)return true;
      V4 q;ll req=need(w,&q);ll gap=up[0][0]-req;if(gap<0)return true;
      // forward prune
      vector<ll> f(S,NEG);f[0]=0;
      array<int,28> diff{};
      {int st=0;for(int j=0;j<=t;j++){auto&e=lay[j][pk[j][st]];for(int i=0;i<L;i++)for(int p=0;p<4;p++)diff[4*i+p]+=DV[(int)e.d[i]][p];st=e.b;}}
      for(int j=0;j<=t;j++){vector<ll> n(S,NEG);size_t k=0;for(auto&e:lay[j]){if(f[e.a]==NEG||up[j+1][e.b]==NEG)continue;ll v=f[e.a]+sc(w,e,L);if(v+up[j+1][e.b]<req)continue;n[e.b]=max(n[e.b],v);lay[j][k++]=e;}lay[j].resize(k);f=n;}
      double nn=0;for(int i=0;i<L;i++)for(int p=0;p<4;p++){diff[4*i+p]-=q[p];nn+=diff[4*i+p]*(double)diff[4*i+p];}
      double gg=(double)gap/1e6; // in units of x/mx
      if(gg<best-1e-9){best=gg;since=0;}else if(++since>12){fac*=0.7;since=0;}
      if(it%8==7||gg<=best)W.push_back(w);
      if(nn==0)break;               // a relaxed solution meets one target exactly: go to the enumeration
      for(int i=0;i<4*L;i++)x[i]=x[i]/mx-fac*(gg+0.02)/nn*diff[i];
    }
    return false;
  }
  // exhaustive enumeration of what is left, with several bounds at once
  vector<vector<vector<ll>>> UP;vector<ll> RQ;vector<vector<vector<ll>>> SC;vector<array<ll,28>> U;
  set<V4> QS;
  void dfs(int j,int st,vector<ll>&acc,N B){
    if(quota)return;if(++nodes>maxnodes){quota=true;return;}
    if(j>t){N q=digprod(B);V4 v=vals(q);if(!QS.count(v))return;for(int i=1;i<L;i++)if(digprod(B+(N)i*s)!=q)return;
      found.push_back(to_string(L)+" "+to_string(t)+" "+str(s)+" "+str(B)+" "+str(q));return;}
    N pw=1;for(int i=0;i<j;i++)pw*=10;
    for(size_t x=0;x<lay[j].size();x++){auto&e=lay[j][x];if(e.a!=st)continue;vector<ll> a2(acc.size());bool ok=true;
      for(size_t c=0;c<acc.size();c++){a2[c]=acc[c]+SC[j][x][c];ll u=UP[c][j+1][e.b];if(u==NEG||a2[c]+u<RQ[c]){ok=false;break;}}
      if(ok)dfs(j+1,e.b,a2,B+pw*e.dig);}
  }
  void enumerate(ll mxn){
    maxnodes=mxn;QS=set<V4>(Q.begin(),Q.end());
    size_t K=min<size_t>(W.size(),40);
    for(size_t i=W.size()-K;i<W.size();i++)U.push_back(W[i]);
    // equality of consecutive products, prime by prime, both signs
    for(int i=0;i<L;i++)for(int p=0;p<4;p++)for(int sg=-1;sg<=1;sg+=2){array<ll,28> w{};w[4*i+p]+=sg;w[4*((i+1)%L)+p]-=sg;U.push_back(w);}
    for(int i=0;i<L;i++){array<ll,28> w{};for(int p=0;p<4;p++)w[4*i+p]=llround(1e6*log2(PR[p]));U.push_back(w);}
    for(auto&w:U){vector<vector<ll>> up;back(w,up,nullptr);UP.push_back(up);RQ.push_back(need(w,nullptr));}
    SC.resize(t+1);for(int j=0;j<=t;j++)for(auto&e:lay[j]){vector<ll> v;for(auto&w:U)v.push_back(sc(w,e,L));SC[j].push_back(v);}
    vector<ll> a(U.size(),0);dfs(0,0,a,0);
  }
};
int main(int c,char**v){
  if(c<4)return 1;int L=atoi(v[1]),t=atoi(v[2]),D=atoi(v[3]);if(L<2||L>7||t>36)return 1;
  for(int d=1;d<10;d++)DV[d]=vals(d);
  N lo=1;for(int i=1;i<t;i++)lo*=10;N hi=lo*10;vector<N> S;
  for(N a=1;a<hi;a*=3)for(N b=a;b<hi;b*=7){for(N x=b;x<hi;x*=2)if(x>=lo)S.push_back(x);for(N x=b*5;x<hi;x*=5)if(x>=lo)S.push_back(x);}
  if(c>4){vector<N> k;for(N x:S)if(find(v+4,v+c,str(x))!=v+c)k.push_back(x);S=k;}
  ll mxn=getenv("NODES")?atoll(getenv("NODES")):20000000;int iters=getenv("ITERS")?atoi(getenv("ITERS")):250;
  int ex=0,en=0,un=0,cores=0;ll tot=0;double T0=omp_get_wtime();
  #pragma omp parallel for schedule(dynamic)
  for(size_t i=0;i<S.size();i++){Solver o;o.L=L;o.t=t;o.D=D;o.s=S[i];o.graph();o.targets();bool r=o.prune(iters);
    if(!r)o.enumerate(mxn);
    #pragma omp critical
    {if(r)ex++;else if(o.quota){un++;printf("UNRESOLVED %d %s\n",t,str(S[i]).c_str());}else en++;tot+=o.nodes;for(auto&f:o.found){cores++;puts(f.c_str());}fflush(stdout);}}
  fprintf(stderr,"L=%d t=%d D=%d steps=%zu excluded=%d enumerated=%d unresolved=%d cores=%d nodes=%lld time=%.1f\n",L,t,D,S.size(),ex,en,un,cores,tot,omp_get_wtime()-T0);
}
