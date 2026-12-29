// Check full column rank of the supplied homogeneous coefficient matrices
// modulo a small prime. All products fit in signed 64-bit arithmetic.
#include <cstdint>
#include <vector>
#include <algorithm>
extern "C" int batch(const int32_t *rows,int rowcount,int ncol,int k,int count,
          const int32_t *choices,int32_t *ranks,int p) {
    if(p<3 || p>1000003) return -1;
    const int m=k*rowcount;
    std::vector<int64_t> A(m*ncol);
    for(int test=0; test<count; test++){
        for(int j=0;j<k;j++){
            int u=choices[k*test+j]; if(u<0 || u>=15) return -2;
            std::copy(rows+u*rowcount*ncol,rows+(u+1)*rowcount*ncol,A.data()+j*rowcount*ncol);
        }
        int r=0;
        for(int col=0;col<ncol;col++){
            int a=r;
            while(a<m && A[a*ncol+col]==0) a++;
            if(a==m) continue;
            if(r!=a) for(int b=col;b<ncol;b++) std::swap(A[a*ncol+b],A[r*ncol+b]);
            auto d=A[r*ncol+col];
            for(int i=r+1;i<m;i++){
                auto c=A[i*ncol+col]; if(c==0) continue;
                for(int b=col+1;b<ncol;b++)
                    A[i*ncol+b]=(d*A[i*ncol+b]-c*A[r*ncol+b])%p;
            }
            r++;
        }
        ranks[test]=r;
    }
    return 0;
}
