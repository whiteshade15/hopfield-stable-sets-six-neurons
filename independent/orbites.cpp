// Relecture : lit "n masque", minimum sur les 2^n n! symetries (masque entier), stabilisateur, tailles d'orbites par cardinal ; a comparer a burnside.
#include <bits/stdc++.h>
#include <thread>
using namespace std; typedef uint64_t u;
int main(int ac,char**av){ int n0=atoi(av[2]); ifstream f(av[1]); int n; u m; vector<u> L; while(f>>n>>m) if(n==n0) L.push_back(m);
 int N=1<<n0; vector<vector<uint8_t>> G; vector<int> p(n0); iota(p.begin(),p.end(),0);
 do for(int s=0;s<N;s++){vector<uint8_t> q(N); for(int x=0;x<N;x++){int y=0;for(int j=0;j<n0;j++) y|=((x>>j&1)^(s>>j&1))<<p[j]; q[x]=y;} G.push_back(q);} while(next_permutation(p.begin(),p.end()));
 vector<u> C(L.size()); vector<long long> O(L.size()); vector<thread> T; for(int t=0;t<4;t++) T.emplace_back([&,t]{for(size_t k=t;k<L.size();k+=4){u b=~0ull;long long st=0; for(auto&q:G){u r=0,z=L[k];while(z){r|=1ull<<q[__builtin_ctzll(z)];z&=z-1;} b=min(b,r); st+=r==L[k];} C[k]=b;O[k]=G.size()/st;}}); for(auto&t:T)t.join();
 map<int,pair<int,long long>> h; long long tot=0; for(size_t k=0;k<L.size();k++){auto&e=h[__builtin_popcountll(L[k])];e.first++;e.second+=O[k];tot+=O[k];}
 printf("n=%d lignes %zu, classes distinctes %zu, somme des orbites %lld\n",n0,L.size(),set<u>(C.begin(),C.end()).size(),tot);
 for(auto&e:h) printf("taille %d : classes %d, ensembles etiquetes %lld\n",e.first,e.second.first,e.second.second); }
