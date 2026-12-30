// n=4: ALL quadruples of threshold functions of 3 variables (104^4), general weights, no ties; sets of stable states obtained
#include <bits/stdc++.h>
using namespace std;int main(){set<int> T;for(int a=-3;a<=3;a++)for(int b=-3;b<=3;b++)for(int c=-3;c<=3;c++)for(int t=-19;t<=19;t+=2){int f=0;for(int x=0;x<8;x++){int s=2*(a*(x&1?1:-1)+b*(x&2?1:-1)+c*(x&4?1:-1))+t; if(s>0)f|=1<<x;}T.insert(f);}
printf("threshold functions %zu\n",T.size());vector<int> st[4];for(int i=0;i<4;i++)for(int f:T){int m=0;for(int x=0;x<16;x++){int y=(x&((1<<i)-1))|((x>>(i+1))<<i);if((f>>y&1)==(x>>i&1))m|=1<<x;}st[i].push_back(m);}
vector<char> R(65536);for(int a:st[0])for(int b:st[1])for(int c:st[2]){int u=a&b&c;for(int d:st[3])R[u&d]=1;}
int k=0;for(int m=1;m<65536;m++)k+=R[m];printf("non-empty sets %d; empty set %d\n",k,R[0]);}
