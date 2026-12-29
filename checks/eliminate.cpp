// Forward Bareiss elimination, back solve simultaneously for 16 free monomials.
// Or calculate the characteristic polynomial with scaled Faddeev-LeVerrier.
#include <gmpxx.h>
#include <vector>
#include <cassert>
#include <iostream>
using namespace std;
using Z=mpz_class;
using Row=vector<Z>; using Mat=vector<Row>;
Z exact(const Z& a,const Z& b){
 Z c;
 assert(b!=0 && mpz_divisible_p(a.get_mpz_t(),b.get_mpz_t()));
 mpz_divexact(c.get_mpz_t(),a.get_mpz_t(),b.get_mpz_t());
 return c;
}
void primitive(Mat& A,Z& d){
 Z g=d;
 for(auto &r:A)for(auto &a:r)g=gcd(g,a);
 d=exact(d,g);for(auto &r:A)for(auto &a:r)a=exact(a,g);
}
Mat prod(const Mat&A,const Mat&B){
 int n=A.size();Mat R(n,Row(n));
 for(int i=0;i<n;++i)for(int k=0;k<n;++k)if(A[i][k]!=0)
 for(int j=0;j<n;++j)if(B[k][j]!=0)
 mpz_addmul(R[i][j].get_mpz_t(),A[i][k].get_mpz_t(),B[k][j].get_mpz_t());
 return R;
}
int main(){
 int m,n;cin>>m>>n;assert(m==140||m==16);
 Mat T(m,Row(n));for(auto& u:T)for(auto& z:u)cin>>z;assert(cin);
 if(m==16){
  Z d;cin>>d;assert(cin&&n==16&&d>0);primitive(T,d);
  Z D=1;Mat U(n,Row(n));for(int i=0;i<n;i++)U[i][i]=1;
  cout<<"1 ";
  for(int k=1;k<=n;k++){
   U=prod(T,U);D*=d;
   Z s=0;for(int a=0;a<n;a++)s-=U[a][a];
   assert(s%k==0);s/=k;
   mpq_class c(s,D);c.canonicalize();cout<<c<<" ";
   for(int a=0;a<n;a++)U[a][a]+=s;
   primitive(U,D);
  }
  for(auto& u:U)for(auto& z:u)assert(z==0);
  cout<<endl;return 0;
 }
 vector<int> p,f;
 Z prev=1;
 for(int j=0;j<n;j++){
   int k=p.size(),q=k;
   while(q<m&&T[q][j]==0)q++;
   if(q==m){f.push_back(j);continue;}
   swap(T[k],T[q]);p.push_back(j);
   Z d=T[k][j];for(int i=k+1;i<m;i++){
     Z a=T[i][j];T[i][j]=0;
     for(int b=j+1;b<n;b++)if(T[i][b]!=0|| (a!=0&&T[k][b]!=0)){
        Z s=T[i][b]*d-a*T[k][b];
        T[i][b]=exact(s,prev);
     }
     // Previously skipped free columns may be nonzero in old pivot rows only.
   }
   prev=d;
 }
 assert(f.size()==16&&p.size()==110);
 Mat red(n,Row(16));
 for(int i=0;i<16;++i)red[f[i]][i]=prev;
 for(int t=109;t>=0;t--){
   int a=p[t];
   for(int i=0;i<16;++i){
     Z z=0;
     for(int k=a+1;k<n;k++)if(T[t][k]!=0)mpz_submul(z.get_mpz_t(),T[t][k].get_mpz_t(),red[k][i].get_mpz_t());
     red[a][i]=exact(z,T[t][a]);
   }
 }
 primitive(red,prev);
 cout<<prev<<endl;for(int i:f)cout<<i<<" ";cout<<endl;
 for(auto& u:red){for(auto &z:u)cout<<z<<" ";cout<<endl;}
}
