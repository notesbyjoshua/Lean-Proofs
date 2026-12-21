// Integer comparisons for Singleton.md. No row or family lists.
#include <algorithm>
#include <cstdlib>
#include <iostream>
#include <numeric>
using namespace std;

constexpr int scale=120;
enum Case { unrestricted, inside, outside, triples };

int stock(int n) { return n<3 ? 0 : (n+1)*(n+1)/4-3; }
int root_loss(int n,int t,int d) {
    int q=(n-1)/d+1, u=min((q+1)/2,(t-1)/d+1);
    return max(0,stock(q)-u*(q+1-u)+2+(u>1));
}

int compare(int n,int t,int p,Case mode,int gross,bool refine) {
    int N=n-t, base=gross-stock(n)-p;
    if (N<3 || !t) return scale*base;
    int D=(N-1)/2, E=(N-1)/4, W=(stock(n)-stock(N))/t;
    int result=scale*n*n;
    for (int b : {1,2,3,6}) {
        if (mode==outside && b*(p-1)>=n) continue;
        int loss=0;
        for (int d : {2,3}) {
            int r=root_loss(n,t,d);
            if (b%d!=0) loss+=r;
            else if (mode==outside) {
                int m=max(0,(n-1)/d+3-p);
                loss+=max(0,r-m*m/4);
            }
        }
        int best=-scale*n*n;
        for (int u : {30,0,15,24,40,60,90,120}) {
            int penalty=0;
            for (int h=1;h<N;h++) {
                int nominal=min(D,h)+min(E,h/3);
                penalty=max(penalty,(scale-u)*nominal-scale*min(h+1,W));
            }
            int value=(base+loss)*scale-t*penalty;
            for (int d=1;d<=D;d++) {
                int q=N/d, r=N%d, a=gcd(d,b), m=q+(r>0);
                int g=(m-1)/2, f=min(2,g), low=(q-1)/2;
                int G=low*(d/a)+(g-low)*((r+a-1)/a);
                int hit=d>=4 ? root_loss(n,t,d) : 0;
                if (mode==triples) {
                    G=min(G,3*f);
                    g=min(g,3*f);
                }
                if (mode==inside) {
                    if (m<p-1) {
                        value-=t*f*u;
                        continue;
                    }
                    G=min(G,1+f);
                    g=min(g,3);
                }
                int manyLines=d>a ? scale*(G-hit-1)+u : 0;
                if (mode==outside) {
                    int oneLine=scale*(g-f)+u*(f+(m>=p-1 ? t-1 : 0));
                    value-=max(oneLine,manyLines);
                } else {
                    int extra=g>=3 ? scale*(g-2)+u*(t+1) : 0;
                    value-=max({t*f*u,extra,manyLines});
                }
            }
            best=max(best,value);
            if (!refine) break;
        }
        result=min(result,best);
    }
    return result;
}

// The pair cap uses the long common interval lemma.
bool capacity() {
    int count=0;
    for (int M=3;M<=51;M++) for (int l=2;l<M;l++) {
        auto E=[](int s) {
            int value=-s;
            for (int j=1;j<=s;j++) for (int i=1;i<=j;i++) value+=(gcd(i,j)==1);
            return value;
        };
        int J=0, Q=0;
        for (int i=1;i<=l;i++) for (int j=1;j<=M;j++) J+=(gcd(i,j)>1);
        for (int i=1;i<=M;i++) for (int j=i+1;j<=M;j++) Q+=(2*(j-i)>M+l);
        if (Q==0) continue;
        if (J+Q>E(l)+E(M)) return false;
        ++count;
    }
    cout<<"Short capacity comparisons "<<count<<endl;
    return true;
}

int main() {
    if (!capacity()) return EXIT_FAILURE;
    int latest=0, latestTriples=0, latestWide=0, minOrder=0, minTail=0, minValue=0, count=0;
    for (int n=13;n<=757;n++) {
        int gross=n*(n-1)/2+2;
        for (int d=2;2*d<n;d++) gross-=stock((n-1)/d+1);
        int worst=n*n, where=-1, noCore=n*n;
        for (int t=0;t<n;t++) {
            ++count;
            int cap=(n+1)/2;
            int value=compare(n,t,cap,unrestricted,gross,false);
            if (n<=55 || value<=0) {
                value=compare(n,t,3,unrestricted,gross,true);
                for (int p=4;p<=cap;p++) for (Case mode : {inside,outside})
                    value=min(value,compare(n,t,p,mode,gross,true));
            }
            // With at most two exterior sites, zero survivors would imply regularity.
            if (t<=2 && value<=0) {
                cout<<"Two-site fallback "<<n<<" "<<t<<endl;
                value=scale;
            }
            if (value<=0) {
                cerr<<"FAILED "<<n<<" "<<t<<" "<<value<<endl;
                return EXIT_FAILURE;
            }
            int survivors=(value+scale-1)/scale;
            if (n>=45) {
                int hit=compare(n,t,3,triples,gross,n<=140);
                noCore=min(noCore,(hit+scale-1)/scale-(3*n-6));
            }
            if (survivors<worst) { worst=survivors; where=t; }
        }
        if (400*worst<=n*n) latest=n;
        if (n<45 || noCore<=0) latestTriples=n;
        if (n<45 || 400*noCore<=n*n) latestWide=n;
        if (!minOrder || 1LL*worst*minOrder*minOrder<1LL*minValue*n*n) {
            minOrder=n; minValue=worst; minTail=where;
        }
        if (n==13 || n==50 || n==98 || n==100 || n==200 || n==400 || n==700 || n==757)
            cout<<"Order, exterior, survivors "<<n<<" "<<where<<" "<<worst<<" (no common crooked triple site, after triples: "<<(n<45 ? 0 : noCore)<<")"<<endl;
    }
    cout<<"Order and exterior comparisons "<<count<<endl;
    cout<<"Smallest ratio "<<minValue<<"/"<<minOrder<<"^2 at "<<minTail<<endl;
    cout<<"Last failures of n^2/400, no-core positivity and no-core n^2/400 "
        <<latest<<" "<<latestTriples<<" "<<latestWide<<endl;
    if (latest>85 || latestTriples>97 || latestWide>101 || count!=286825) return EXIT_FAILURE;
}
