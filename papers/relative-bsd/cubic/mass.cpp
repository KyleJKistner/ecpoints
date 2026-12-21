// Exact integer sums for quadratic Dirichlet characters.
// Compile with g++ -std=c++17 -O3 -fopenmp mass.cpp -o mass
#include <algorithm>
#include <array>
#include <cassert>
#include <cmath>
#include <cstdint>
#include <iostream>
#include <vector>
using I = int64_t;
constexpr int B = 100000;
constexpr I Q = 100000000000000000LL;
constexpr int T = 100000;
static I a[2*B+1], b[2*B+1];
static int sp[B+1];
struct Result { int d,k,split; I s1,s2,m; };
static Result out[2*B+1];
static int mod(int a,int b){ return (a%b+b)%b; }
int main(){
  for(int i=1;i<=B*2;i++){a[i]=Q/i; b[i]=Q/(I(i)*i);}
  for(int p=2;p<=B;p++) if(!sp[p]) for(int j=p;j<=B;j+=p) if(!sp[j])sp[j]=p;
  #pragma omp parallel for schedule(dynamic,16)
  for(int d=-B;d<=B;d++){
    if(d==0 || d==1)continue;
    int t=d;
    if(mod(d,4)!=1){
      if(d%4) continue;
      t=d/4;
      if(mod(t,4)!=2 && mod(t,4)!=3)continue;
    }
    bool sf=true;
    for(int z=std::abs(t);z>1;){
      int p=sp[z]; z/=p;
      if(z%p==0){sf=false;break;}
    }
    if(!sf)continue;
    int D=std::abs(d), r=d;
    std::vector<int8_t> chi(D+1,1);
    for(int z=D;z>1;){
      int p=sp[z]; z/=p;
      if(p==2)continue;
      r/=(p%4==1?p:-p);
      std::vector<int8_t> leg(p,-1);
      leg[0]=0;
      for(int j=1;j<=p/2;j++)leg[(I(j)*j)%p]=1;
      for(int i=0;i<D;i+=p)for(int j=0;j<p;j++)chi[i+j]*=leg[j];
    }
    assert(r==1||r==-4||r==8||r==-8);
    if(r!=1)for(int j=0;j<D;j++){
      if(!(j&1))chi[j]=0;
      else{
        if(r<0 && j%4==3)chi[j]*=-1;
        if(std::abs(r)==8 && (j%8==3 || j%8==5))chi[j]*=-1;
      }
    }
    assert(chi[0]==0 && chi[1]==1);
    I m=0,zero=0,s1=0,s2=0;
    for(int j=1;j<D;j++){m+=I(j)*chi[j];zero+=chi[j];}
    assert(zero==0);
    int k=(T+D-1)/D;
    for(int h=0;h<k;h++){
      for(int j=1;j<D;j++){
        s1+=a[h*D+j]*chi[j]; s2+=b[h*D+j]*chi[j];
      }
    }
    out[d+B]={d,k,chi[11%D],s1,s2,m};
  }
  for(auto row:out)if(row.d)std::cout<<row.d<<" "<<row.k<<" "<<row.split<<" "<<row.s1<<" "<<row.s2<<" "<<row.m<<"\n";
}
