// Direct scan of all integers n in [A, N): no theory used. Prints the records and the number of
// starts of maximal length 2, 3 and 4. Build: gcc -O3 -march=native -o direct_scan direct_scan.c
// Usage: ./direct_scan A N
#include <stdio.h>
#include <stdlib.h>
static inline long P(long n){long p=1;while(n){p*=n%10;if(!p)return 0;n/=10;}return p;}
int main(int c,char**v){long A=atol(v[1]),N=atol(v[2]);int best=1;long cnt[8]={0};for(long n=A;n<N;n++){long p=P(n);if(!p)continue;int l=1;long m=n+p;while(P(m)==p){l++;m+=p;}if(l>=2)cnt[l]++;if(l>best){best=l;printf("%d %ld product %ld\n",l,n,p);}}printf("[%ld,%ld) lengths 2, 3, 4:%ld %ld %ld\n",A,N,cnt[2],cnt[3],cnt[4]);}
