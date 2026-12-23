// Parallel (one step at a time) version of bench.cpp by Codex (PEM-six), same search: cores of L terms for given steps s.
// Usage: g++ -O3 -march=native -fopenmp -o seven_term_cores seven_term_cores.cpp && ./seven_term_cores 7 30 30 736220301950602607519802064896
#include <bits/stdc++.h>
#include <omp.h>
using namespace std;
using U=uint64_t; using N=__uint128_t;
string dec(N x){return x?dec(x/10)+char('0'+x%10):"";}
N prod(N x){N r=1;while(x){r*=x%10;x/=10;}return r;}
int val(N x,int p){int r=0;while(x%p==0){r++;x/=p;}return r;}
struct Edge{int dst; U sig,a,b,digit;};
struct Node{vector<Edge> down,up; U ways=0,ends=0;};
using C=array<int,7>;
struct Search{
 int L,t,h; N s,shift; int m3,m7;
 vector<Node> g;
 U mask=0x8080808080808080ULL,ini3=0,ini7=0;
 vector<unsigned> tab;
 U hits=0,look=0,add=0,found=0;
 vector<pair<U,U>> candidates;
 void build(){
  mt19937_64 rnd(721076);U w[7]={},k[4],D[10]={};
  for(auto& x:k)x=rnd();
  for(int j=1;j<L;j++){w[j]=rnd();w[0]-=w[j];}
  for(int i=1;i<=9;i++)for(int j=0;j<4;j++)D[i]+=k[j]*val(i,array<int,4>{2,3,5,7}[j]);
  m3=val(s,3);m7=val(s,7);
  for(int i=0;i<L;i++){ini3|=U(127-m3)<<(8*i);ini7|=U(127-m7)<<(8*i);}
  map<C,int> layer{{C{},0}};g.emplace_back();g[0].ways=1;
  N power=1;shift=1;for(int i=0;i<h;i++)shift*=10;
  for(int j=0;j<=t;j++,power*=10){
   map<C,int> next;
   for(auto [c,v]:layer)for(int d=(j==t?0:1);d<10;d++){
    C nc{};U e=0,a=0,b=0;bool ok=true;
    for(int i=0;i<L;i++){
     int x=c[i]+d+i*int(s/power%10),r=x%10;
     if((!r&&j<t)||(j==t&&x>=10)){ok=false;break;}
     nc[i]=x/10;e+=w[i]*D[r];
     a|=U(r==9?2:r==3||r==6)<<(8*i);b|=U(r==7)<<(8*i);
    }
    if(!ok)continue;
    if(!next.count(nc)){next[nc]=g.size();g.emplace_back();}
    int y=next[nc];U dig=d*U(j<h?power:power/shift);
    g[y].ways+=g[v].ways;
    if(j<h)g[y].down.push_back({v,e,a,b,dig});
    else g[v].up.push_back({y,-e,a,b,dig});
    if(j==t)g[y].ends=1;
   }
   layer=next;
  }
  for(int v=int(g.size())-1;v>=0;v--)for(auto& x:g[v].up)g[v].ends+=g[x.dst].ends;
 }
 void verify(U lo,U hi){
  N B=hi*shift+lo,Q=prod(B);if(!Q||val(Q,3)>m3||val(Q,7)>m7)return;
  for(int i=1;i<L;i++)if(prod(B+i*s)!=Q)return;
  
  #pragma omp atomic
  found++;
  #pragma omp critical
  cout<<L<<" "<<t<<" "<<dec(s)<<" "<<dec(B)<<" "<<dec(Q)<<endl;
 }
 struct Part{U z,a,b,num;};
 using Group=vector<vector<Part>>;
 struct Pair{Group left,right;};
 int bits;
 U bm;
 // Enumerate all paths out to depth stop, grouping by their end state and residue.
 void paths(int v,int depth,bool upper,Part f,map<int,Group>& groups){
  if(!depth){
   Group& group=groups[v]; if(group.empty())group.resize(bm+1);
   group[f.z&bm].push_back(f);return;
  }
  for(auto& x:upper?g[v].up:g[v].down){
   Part p={f.z+x.sig,f.a+x.a,f.b+x.b,f.num+x.digit};
   if(!(((p.a+ini3)|(p.b+ini7))&mask))paths(x.dst,depth-1,upper,p,groups);
  }
 }
 vector<Pair> prepare(int v,bool upper){
  int len=upper?t+1-h:h,cut=len/2;
  map<int,Group> mid;paths(v,cut,upper,{},mid);
  vector<Pair> res;
  for(auto& [y,first]:mid){
   map<int,Group> tail;paths(y,len-cut,upper,{},tail);
   for(auto& [end,last]:tail)res.push_back({first,move(last)});
  }
  return res;
 }
 // A 64-bit Bloom word is a negative test only. All positives are checked again.
 struct Work{vector<U> bf;vector<pair<U,U>> todo;vector<unsigned> word;};
 inline static U tags[65536];
 U tag(U z){return tags[z>>48];}
 template<int pass> void join(const vector<Pair>& groups,U r,Work& k){
  auto& bf=k.bf;auto& todo=k.todo;auto& word=k.word;
  const U M=bf.size()-1;
  for(auto& pair:groups)for(U j=0;j<=bm;j++){
   auto& A=pair.left[j];auto& B=pair.right[(r-j)&bm];
   if(A.empty()||B.empty())continue;
   for(auto x:A){
    auto a=x.a+ini3,b=x.b+ini7;
    for(const auto& y:B){
     U z=x.z+y.z;
     U idx=(z>>bits)&M;
     if constexpr(pass==0){
      if(((a+y.a)|(b+y.b))&mask)continue;
      bf[idx]|=tag(z);
     }else if constexpr(pass==1){
      U f=tag(z);
      if((bf[idx]&f)!=f)continue;
      if(((a+y.a)|(b+y.b))&mask)continue;
      todo.emplace_back(z,x.num+y.num);
     }else{
      if(!(word[(idx>>5)]&(1u<<(idx&31))))continue;
      auto it=lower_bound(todo.begin(),todo.end(),make_pair(z,U(0)));
      for(;it!=todo.end()&&it->first==z;it++)verify(x.num+y.num,it->second);
     }
    }
   }
  }
 }
 // Cut position minimising the number of partial paths to enumerate (2 passes below, 1 above, 1.6 weight for writes).
 double cost=0;
 int choose(){
  vector<map<C,double>> f(t+2),b(t+2);vector<vector<tuple<C,C>>> ed(t+1);
  f[0][C{}]=1;N x=s;
  for(int j=0;j<=t;j++,x/=10)for(auto&[c,v]:f[j])for(int d=1;d<10;d++){
   C nc{};bool ok=true;for(int i=0;i<L;i++){int y=c[i]+d+i*int(x%10);if(y%10==0||(j==t&&y>=10)){ok=false;break;}nc[i]=y/10;}
   if(ok){f[j+1][nc]+=v;ed[j].push_back({c,nc});}}
  for(auto&[c,v]:f[t+1])b[t+1][c]=1;
  for(int j=t;j>=0;j--)for(auto&[c,n]:ed[j]){auto it=b[j+1].find(n);if(it!=b[j+1].end())b[j][c]+=it->second;}
  int best=(t+1)/2;cost=1e300;
  for(int j=max(2,t-17);j<=min(18,t-1);j++){double z=0;for(auto&[c,v]:b[j])z+=2.5*f[j][c]+v;if(z<cost)cost=z,best=j;}
  return best;
 }
 void run(int cap){
  h=choose();build();
  if(!g[0].ends && g.size()==1)return;
  for(int v=0;v<int(g.size());v++)if(g[v].ends&&!g[v].down.empty()){
   int w=64-__builtin_clzll(g[v].ways);
   bits=max(0,min(18,w-cap+1));
   bm=(U(1)<<bits)-1;
   if(getenv("VERB"))cerr<<"h "<<h<<" cost "<<cost<<" state "<<v<<" paths "<<g[v].ways<<" / "<<g[v].ends<<" bits "<<bits<<" cpu "<<clock()/1e6<<endl; auto low=prepare(v,false),high=prepare(v,true);
   const U size=U(1)<<max(9,min(cap,w+1));
   U done=0;double t0=omp_get_wtime();
   #pragma omp parallel
   {Work k;
   #pragma omp for schedule(dynamic,4)
   for(U r=0;r<=bm;r++){
    k.bf.assign(size,0);k.todo.clear();
    join<0>(low,r,k);join<1>(high,r,k);
    if(!k.todo.empty()){
     #pragma omp atomic
     hits+=k.todo.size();
     sort(k.todo.begin(),k.todo.end());
     k.word.assign(size>>5,0);
     for(auto x:k.todo){U idx=(x.first>>bits)&(size-1);k.word[idx>>5]|=1u<<(idx&31);}
     join<2>(low,r,k);
    }
    #pragma omp critical
    {done++;if(getenv("VERB")&&done%max<U>(1,(bm+1)/8)==0)cerr<<"  "<<done<<"/"<<bm+1<<" hits "<<hits<<" t "<<omp_get_wtime()-t0<<endl;}
   }}
  }
 }
};
int main(int argc,char**argv){
 mt19937_64 rnd(734); for(auto& tag:Search::tags){tag=0;for(int j=0;j<8;j++)tag|=U(1)<<(8*j+(rnd()&7));}
 if(argc<4)return 1;
 int L=atoi(argv[1]),a=atoi(argv[2]),b=atoi(argv[3]);
 if(L<4||L>7||a<2||b>34||a>b)return 1;
 vector<pair<int,N>> jobs;
 for(int t=a;t<=b;t++){
  N top=1;for(int j=0;j<t;j++)top*=10;
  for(N x=1;x<top;x*=3)for(N y=x;y<top;y*=7)
   for(int p:{2,5})for(N z=y*(p==2?1:5);z<top;z*=p)
    if(z>=top/10 && (argc==4||find(argv+4,argv+argc,dec(z))!=argv+argc))jobs.emplace_back(t,z);
 }
 U done=0,tot=0;
 for(size_t j=0;j<jobs.size();j++){
  Search r;r.L=L;tie(r.t,r.s)=jobs[j];
  if(getenv("COST")){int h=r.choose();cout<<r.t<<" "<<dec(r.s)<<" "<<h<<" "<<r.cost<<"\n";continue;}double t1=omp_get_wtime();r.run(19);
  #pragma omp critical
  {
   done++;tot+=r.found;
   if(done%50==0||argc>4||done==jobs.size())cerr<<done<<"/"<<jobs.size()<<" "<<dec(r.s)<<" candidates "<<r.hits<<" total "<<tot<<" cost "<<r.cost<<" time "<<omp_get_wtime()-t1<<endl;
  }
 }
}
