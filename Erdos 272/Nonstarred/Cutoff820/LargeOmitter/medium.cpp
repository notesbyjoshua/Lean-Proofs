// Direct checks of the medium range in O'Keefe (11.8).
#include <algorithm>
#include <iostream>
#include <numeric>
int main() {
    static int C[1600][1600];
    for(int i=1;i<1600;++i) for(int j=1;j<1600;++j)
        C[i][j]=C[i-1][j]+C[i][j-1]-C[i-1][j-1]+(std::gcd(i,j)==1);
    for(int h=288;h<1600;++h) for(int b=0;b<=h;++b) {
        int a=h-b;
        int ordered=C[a][a]+C[b][b]+2*C[a][b];
        if (1000LL*ordered<607LL*h*h) return 1;
    }
    for(int b=1;b<1600;++b) for(int r=0;r<b;++r)
        if (100*(C[r][b]-C[r][r])>61*r*(b-r)+100*b) return 2;
    std::cout<<"medium estimates passed\n";
}
