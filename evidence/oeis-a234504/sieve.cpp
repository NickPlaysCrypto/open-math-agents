// Find prime divisors p <= P of 2^e - c for 1 <= e <= N by baby steps and giant steps.
#include <cstdio>
#include <cstdlib>
#include <cstdint>
#include <cassert>
#include <vector>
#include <algorithm>
using namespace std;
using U=uint64_t;
int main(int argc,char**argv){
 int N=atoi(argv[1]),P=atoi(argv[2]),c=atoi(argv[3]);
 assert(N<2000000 && P<1000000000 && abs(c)<100);
 vector<int> div(N+1,0);
 vector<bool>comp(P/2+1);
 for(int i=3;i*i<=P;i+=2)if(!comp[i/2])for(int j=i*i;j<=P;j+=2*i)comp[j/2]=true;
 const int B=512,H=2048;
 int seen[H]={},keys[H]={},which[H]={};
 for(int p=3;p<=P;p+=2)if(!comp[p/2]&&c%p){
  int q=(p+c%p)%p;
  int a=1;
  // find q*2^i = 2^(j*B), i=0..B-1, j>=1. If ord < B, directly enumerate.
  int i=0;
  for(;i<B;i++){
   int key=int(U(q)*2654435769U & (H-1));
   while(seen[key]==p){if(keys[key]==q)break;key=(key+1)&(H-1);}
   if(seen[key]==p)break;
   seen[key]=p;keys[key]=q;which[key]=i;
   q+=q;if(q>=p)q-=p;
   a+=a;if(a>=p)a-=p;
  }
  if(i<B){
   q=(p+c%p)%p;
   int u=1;
   for(int d=1;d<=i;d++){
    u+=u;if(u>=p)u-=p;
    if(u==q)for(int e=d;e<=N;e+=i)if(!div[e])div[e]=p;
   }
  }else{
   U inv=~U(0)/p;
   int u=a;
   for(int j=B;j<N+B;j+=B){
    int key=int(U(u)*2654435769U & (H-1));
    while(seen[key]==p){
     if(keys[key]==u){int e=j-which[key];if(e<=N&&!div[e])div[e]=p;break;}
     key=(key+1)&(H-1);
    }
    U v=U(u)*a;u=v-U((__uint128_t(v)*inv)>>64)*p;if(u>=p)u-=p;
   }
  }
 }
 for(int i=1;i<=N;i++)printf("%d\n",div[i]);
}
