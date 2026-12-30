// Relecture : compte les classes stockables (asym) par la formule de Burnside, sans forme canonique ni LP.
// usage : burnside n  -> liste des fonctions a seuil de n-1 variables (poids entiers, puis symetries), compte par taille.
#include <bits/stdc++.h>
#include <thread>
#include <atomic>
using namespace std; typedef uint64_t u; typedef unsigned __int128 u128;
int n,N;
vector<uint32_t> seuil(int d){ // fonctions a seuil strictes de d variables +-1
  set<uint32_t> F; int D=1<<d; int B= d<=3?3:(d==4?5:9);
  vector<int> w(d); set<uint32_t> base;
  function<void(int,int)> rec=[&](int k,int mx){
    if(k==d){ vector<int> v(D); for(int x=0;x<D;x++){int s=0;for(int j=0;j<d;j++) s+=(x>>j&1)?w[j]:-w[j]; v[x]=s;}
      vector<int> t(v); sort(t.begin(),t.end()); t.erase(unique(t.begin(),t.end()),t.end());
      vector<int> cuts={t[0]-1}; for(int c:t) cuts.push_back(c);           // f=1 ssi v>c
      for(int c:cuts){uint32_t m=0; for(int x=0;x<D;x++) if(v[x]>c) m|=1u<<x; base.insert(m);} return;}
    for(int a=0;a<=mx;a++){w[k]=a;rec(k+1,a);} };
  rec(0,B);
  vector<int> p(d); iota(p.begin(),p.end(),0);
  do for(int s=0;s<D;s++){ vector<int> q(D); for(int x=0;x<D;x++){int y=0;for(int j=0;j<d;j++) y|=(x>>j&1)<<p[j]; q[x]=y^s;}
    for(uint32_t m:base){uint32_t r=0; for(int x=0;x<D;x++) if(m>>x&1) r|=1u<<q[x]; F.insert(r);} } while(next_permutation(p.begin(),p.end()));
  return vector<uint32_t>(F.begin(),F.end()); }
vector<vector<u>> A; // A[i] : pour chaque fonction g, masque des x avec x_i = g(x sans i)
typedef array<vector<u>,6> Li;
struct Ctx{ vector<u> orb; /*orbites sous <g>*/ array<long long,33> cnt{}; };
void dfs(Ctx&c,const Li&L,u S,int k0,u allowed){ // S stockable non vide deja compte
  for(size_t k=k0;k<c.orb.size();k++){ u o=c.orb[k]; if((o&allowed)!=o) continue;
    Li M; u al=~0ull; bool ok=true;
    for(int i=0;i<n&&ok;i++){ u un=0; auto&s=L[i]; auto&d=M[i]; d.reserve(s.size()/2+1); for(u a:s) if((a&o)==o){d.push_back(a);un|=a;} if(d.empty()) ok=false; al&=un; }
    if(!ok) continue; u T=S|o; c.cnt[__builtin_popcountll(T)]++; dfs(c,M,T,k+1,al); } }
int main(int ac,char**av){ n=atoi(av[1]); N=1<<n; auto F=seuil(n-1); fprintf(stderr,"fonctions a seuil de %d variables : %zu\n",n-1,F.size());
  A.resize(n); u full=N==64?~0ull:((1ull<<N)-1);
  for(int i=0;i<n;i++) for(uint32_t g:F){u m=0; for(int x=0;x<N;x++){int r=(x&((1<<i)-1))|((x>>(i+1))<<i); if((g>>r&1)==(uint32_t)(x>>i&1)) m|=1ull<<x;} A[i].push_back(m);}
  // classes de conjugaison du groupe : type de cycles signe
  map<vector<pair<int,int>>,pair<vector<int>,long long>> cl; vector<int> p(n); iota(p.begin(),p.end(),0); long long G=0;
  do for(int s=0;s<N;s++){ G++; vector<pair<int,int>> t; int vu=0; for(int i=0;i<n;i++) if(!(vu>>i&1)){int l=0,sg=0,j=i; while(!(vu>>j&1)){vu|=1<<j;l++;sg^=s>>j&1;j=p[j];} t.push_back({l,sg});}
    sort(t.begin(),t.end()); auto it=cl.find(t); if(it==cl.end()){vector<int> q(N); for(int x=0;x<N;x++){int y=0;for(int j=0;j<n;j++) y|=((x>>j&1)^(s>>j&1))<<p[j]; q[x]=y;} cl[t]={q,1};} else it->second.second++; } while(next_permutation(p.begin(),p.end()));
  printf("groupe %lld, classes de conjugaison %zu\n",G,cl.size());
  vector<long double> dummy; array<__int128,33> tot{}; array<long long,33> etiq{};
  Li L0; for(int i=0;i<n;i++) L0[i]=A[i];
  for(auto&kv:cl){ auto&q=kv.second.first; long long mult=kv.second.second; vector<u> orb; u vu=0; for(int x=0;x<N;x++) if(!(vu>>x&1)){u o=0;int y=x;while(!(o>>y&1)){o|=1ull<<y;y=q[y];} vu|=o; orb.push_back(o);}
    bool id=orb.size()==(size_t)N; array<long long,33> sum{};
    // taches : premiers deux niveaux
    struct T{Li L;u S;int k;u al;}; vector<T> ts; Ctx c0; c0.orb=orb;
    for(size_t k=0;k<(id?1:orb.size());k++){ Li M;u al=full;bool ok=true; for(int i=0;i<n;i++){u un=0;for(u a:L0[i]) if((a&orb[k])==orb[k]){M[i].push_back(a);un|=a;} if(M[i].empty())ok=false; al&=un;} if(!ok)continue;
      sum[__builtin_popcountll(orb[k])]++;
      for(size_t l=k+1;l<orb.size();l++) if((orb[l]&al)==orb[l]){ Li M2;u a2=full;bool o2=true; for(int i=0;i<n;i++){u un=0;for(u a:M[i]) if((a&orb[l])==orb[l]){M2[i].push_back(a);un|=a;} if(M2[i].empty())o2=false;a2&=un;} if(!o2)continue;
        u S=orb[k]|orb[l]; sum[__builtin_popcountll(S)]++; ts.push_back({M2,S,(int)l+1,a2}); } }
    atomic<size_t> nx{0}; vector<thread> th; mutex mu; for(int t=0;t<4;t++) th.emplace_back([&]{ Ctx c; c.orb=orb; size_t j; while((j=nx++)<ts.size()) dfs(c,ts[j].L,ts[j].S,ts[j].k,ts[j].al); lock_guard<mutex> g(mu); for(int k=0;k<33;k++) sum[k]+=c.cnt[k];}); for(auto&t:th)t.join();
    if(id) for(int k=1;k<33;k++){ __int128 z=(__int128)sum[k]*N; assert(z%k==0); sum[k]=(long long)(z/k); etiq[k]=sum[k]; } // seuls les S contenant 0 ont ete parcourus
    for(int k=1;k<33;k++) tot[k]+=(__int128)sum[k]*mult; }
  long long all=0,le=0; for(int k=1;k<33;k++) if(tot[k]){assert(tot[k]%G==0); long long c=tot[k]/G; all+=c; le+=etiq[k]; printf("taille %d : classes %lld, ensembles etiquetes %lld\n",k,c,etiq[k]);}
  printf("n=%d TOTAL classes %lld, ensembles %lld\n",n,all,le); }
