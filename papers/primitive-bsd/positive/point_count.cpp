#include <algorithm>
#include <cstdint>
#include <cstdio>
#include <cstdlib>
#include <vector>
long long trace(long long l) {
    std::vector<signed char> legendre(l, -1);
    legendre[0]=0;
    for(long long x=1; x<=(l-1)/2; ++x) legendre[x*x%l]=1;
    long long res=0;
    // 1 + 4(x^3 - x^2 - 10x - 20) has initial differences -79,-40,16,24.
    long long z=l-79, d=l-40, e=16;
    for(long long x=0; x<l; ++x) {
        res-=legendre[z];
        z+=d; if(z>=l) z-=l;
        d+=e; if(d>=l) d-=l;
        e+=24; if(e>=l) e-=l;
    }
    return res;
}
int main(int argc,char**argv) {
    for (int i=1;i<argc;i++) {
        long long L=std::atoll(argv[i]);
        if (L<=79 || L>=150000000) return 2;
        std::printf("%lld %lld\n", L, trace(L));
    }
    return 0;
}
