#include<bits/stdc++.h>
using namespace std;
using N=__uint128_t;using U=uint64_t;
string dec(N x){return x?dec(x/10)+char('0'+x%10):"";}
int val(N x,int p){int a=0;while(x%p==0)x/=p,a++;return a;}
using C=array<int,6>;using V=array<int,24>;
struct Edge{int dst,d;V a;};
struct Node{int bound,up;vector<Edge> edges;int pick;};
const int R=256,H=36*R;
int dot(const V& x,const V& y){return inner_product(x.begin(),x.end(),y.begin(),0);}
struct Search{
 vector<Node> g;int D,t;N s;
 bool run(){
  int primes[]={2,3,5,7};
  V target{},w{};
  int a=s%5==0?-6:s%2==0?2:0;
  for(int i=0;i<6;i++)for(int j=0;j<4;j++){
   target[i*4+j]=val(s,primes[j]);
   w[i*4+j]=R*array<int,4>{a,3,-a,6}[j];
  }
  map<C,int> layer{{C{},0}};g.emplace_back();N step=s;
  for(int j=0;j<=t;j++,step/=10){
   map<C,int> next;
   for(auto [c,v]:layer)for(int d=1;d<10;d++){
    C nc{};V cost{};bool ok=1;
    for(int i=0;i<6;i++){
     int z=c[i]+d+i*int(step%10),r=z%10;nc[i]=z/10;
     if((!r&&j<t)||(j==t&&z>=10)){ok=false;break;}
     if(r)for(int l=0;l<4;l++)cost[4*i+l]=val(r,primes[l]);
    }
    if(!ok)continue;
    if(!next.count(nc)){next[nc]=g.size();g.emplace_back();}
    g[v].edges.push_back({next[nc],d,cost});
   }
   layer=next;if(layer.empty())return true;
  }
  int end=layer.begin()->second;
  for(int it=0;it<120;it++){
   int cap[4]={};for(int i=0;i<24;i++)cap[i%4]+=w[i];
   assert(cap[0]+cap[2]==0&&cap[0]<=12*R&&cap[2]<=36*R&&cap[1]<=18*R&&cap[3]<=36*R);
   for(int v=end-1;v>=0;v--){
    Node& n=g[v];n.bound=INT_MIN;
    int j=0;
    for(auto& e:n.edges){
     if(g[e.dst].bound!=INT_MIN){
      int b=dot(w,e.a)+g[e.dst].bound;
      if(b>n.bound)n.bound=b,n.pick=j;
     }
     j++;
    }
   }
   int req=dot(w,target)-H*(D-t-1);
   if(g.front().bound<req)return true;
   // An edge with insufficient best possible total score can never be used.
   for(auto& n:g)n.up=INT_MIN;
   g[0].up=0;
   for(int v=0;v<end;v++){
    auto& n=g[v];int keep=0;
    for(int j=0;j<int(n.edges.size());j++){
     auto& e=n.edges[j];auto& to=g[e.dst];
     if(n.up==INT_MIN||to.bound==INT_MIN)continue;
     int x=n.up+dot(w,e.a);
     if(x+to.bound<req)continue;
     to.up=max(to.up,x);
     if(j==n.pick)n.pick=keep;
     n.edges[keep++]=e;
    }
    n.edges.resize(keep);
   }
   V diff=target;
   for(int v=0;v!=end;){
    auto &e=g[v].edges[g[v].pick];
    for(int j=0;j<24;j++)diff[j]-=e.a[j];
    v=e.dst;
   }
   int den=dot(diff,diff);
   int gap=g.front().bound+H*(D-t-1)-dot(w,target);
   if(!den)break;
   int rate=max(1,3*(gap+H/10)/den);
   for(int j=0;j<24;j++)w[j]+=rate*diff[j];
   int sums[4]={};for(int i=0;i<24;i++)sums[i%4]+=w[i];
   int c=clamp((sums[0]-sums[2])/2,-36*R,12*R);
   int goal[]={c,min(18*R,sums[1]),-c,min(36*R,sums[3])};
   for(int j=0;j<4;j++){
    int delta=goal[j]-sums[j];
    for(int i=6;i>0;i--){w[4*i-4+j]+=delta/i;delta-=delta/i;}
   }
   for(auto x:w)if(abs(x)>50000)return false;
  }
  return false;
 }
};
int main(int argc,char** argv){
 if(argc!=4)return 1;
 int L=atoi(argv[1]),Hmax=atoi(argv[2]),D=atoi(argv[3]);
 if(L<20||Hmax>33||D>34||L<2||Hmax<L||Hmax>=D)return 1;
 N top=1;
 for(int t=1;t<=Hmax;t++){
  top*=10;if(t<L)continue;
  U count=0,left=0;
  for(N x=1;x<top;x*=3)for(N y=x;y<top;y*=7)
   for(int p:{2,5})for(N z=y*(p==2?1:5);z<top;z*=p)
    if(z>=top/10){
     Search r;r.D=D;r.s=z;r.t=t;
     if(!r.run()){cout<<t<<" "<<dec(z)<<endl;left++;}
     count++;
    }
  cerr<<t<<" "<<count<<" "<<left<<" "<<clock()/1e6<<endl;
 }
}
