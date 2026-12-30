// Classes (up to symmetries of the cube) of non-empty sets S whose states can all be stable together
// in a loop-free threshold network with general weights: for each neuron i the dichotomy must be separable.
// usage: ./enumerate n > masks.txt   (n <= 6)
#include <bits/stdc++.h>
#include <thread>
using namespace std; typedef uint64_t u64; typedef uint32_t u32;
int n,N; vector<array<uint8_t,64>> G; vector<u32> T;
void gent(int m){ // threshold functions of m variables, integer weights |w|<=5
  set<u32> R; int M=1<<m; vector<int> w(m);
  function<void(int,int)> go=[&](int k,int mx){ if(k==m){
      vector<int> p(m); iota(p.begin(),p.end(),0); vector<int> v=w; sort(v.begin(),v.end());
      do{ for(int sg=0;sg<M;sg++){ int val[64]; set<int> vs; for(int x=0;x<M;x++){int s=0;for(int j=0;j<m;j++) if(x>>j&1) s+=(sg>>j&1)?-v[j]:v[j]; val[x]=s; vs.insert(s);}
          vs.insert(100); for(int t:vs){u32 f=0; for(int x=0;x<M;x++) if(val[x]>=t) f|=1u<<x; R.insert(f);} } }while(next_permutation(v.begin(),v.end()));
      return;} for(int a=0;a<=mx;a++){w[k]=a;go(k+1,a);} };
  go(0,5); T.assign(R.begin(),R.end()); }
inline u32 del(u64 S,int i,int b){ u32 r=0; for(u64 t=S;t;t&=t-1){int x=__builtin_ctzll(t); if((x>>i&1)==b){ int y=(x&((1<<i)-1))|((x>>(i+1))<<i); r|=1u<<y;}} return r;}
bool ok(u64 S){ for(int i=0;i<n;i++){ u32 P=del(S,i,1),Q=del(S,i,0); if(P&Q) return false; bool g=false; for(u32 f:T) if(!(P&~f)&&!(Q&f)){g=true;break;} if(!g) return false;} return true;}
u64 canon(u64 S){ int e[64],k=0; for(u64 t=S;t;t&=t-1) e[k++]=__builtin_ctzll(t); u64 b=~0ull; for(auto&g:G){u64 r=0; for(int j=0;j<k;j++) r|=1ull<<g[e[j]]; if(r<b) b=r;} return b;}
int main(int c,char**v){ n=atoi(v[1]); N=1<<n; gent(n-1); fprintf(stderr,"threshold functions of %d variables: %zu\n",n-1,T.size());
  vector<int> p(n); iota(p.begin(),p.end(),0); do for(int f=0;f<N;f++){array<uint8_t,64> g{}; for(int x=0;x<N;x++){int y=0; for(int i=0;i<n;i++) y|=((x>>p[i])&1)<<i; g[x]=y^f;} G.push_back(g);} while(next_permutation(p.begin(),p.end()));
  vector<u64> lev={1}; int k=1; while(!lev.empty()){ fprintf(stderr,"size %d classes %zu\n",k,lev.size()); for(u64 s:lev) printf("%llu\n",(unsigned long long)s); fflush(stdout);
    int th=4; vector<vector<u64>> out(th); vector<thread> tt; atomic<size_t> ix{0};
    for(int a=0;a<th;a++) tt.emplace_back([&,a]{ unordered_set<u64> loc; size_t q; while((q=ix++)<lev.size()){ u64 S=lev[q]; for(int y=0;y<N;y++){ if(S>>y&1) continue; bool nb=false; for(int i=0;i<n;i++) if(S>>(y^(1<<i))&1) nb=true; if(nb) continue; u64 t=S|1ull<<y; if(!ok(t)) continue; loc.insert(canon(t)); } } out[a].assign(loc.begin(),loc.end()); });
    for(auto&t:tt) t.join(); vector<u64> nx; for(auto&o:out) nx.insert(nx.end(),o.begin(),o.end()); sort(nx.begin(),nx.end()); nx.erase(unique(nx.begin(),nx.end()),nx.end()); lev=nx; k++; } }
