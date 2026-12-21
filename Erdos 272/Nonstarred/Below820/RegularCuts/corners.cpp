// Scalar bounds in Corners.md. All prices in the weighted sum round up.
#include <algorithm>
#include <cstdlib>
#include <iostream>
#include <vector>
using namespace std;
using Int = long long;
constexpr Int unit = 1000000;
constexpr int lim = 758;
Int correction[lim][lim], share[lim];
int k, exc[lim][lim], sqroot[lim];

Int up(Int x, int y) { return (x+y-1)/y; }
int marks(int q) { return max(0,q-1)/(k-1); }
Int rates[lim], wmax[lim][lim];

Int rate(int h) { return rates[h]; }

void prepare() {
    for (int i=0;i<lim;i++) {
        int s=0;
        while ((s+1)*(s+1)<=i) ++s;
        sqroot[i]=s;
        for (int d=2;d<i;d++) if (i%d==0)
            for (int r=1;r<=i;r++) exc[i][r]+=(r+d-1)/d;
    }
}
void prices(int A,int B) {
    for (int t=k;t<lim;t++) for (int l=k;l<lim;l++)
        wmax[t][l]=max(wmax[t][l-1],up(unit*A*l,A*l*(l-1)+B*t*(t-1)));
    for (int h=1;h<lim;h++) rates[h]=max(rates[h-1],wmax[k][lim-1]+(h-1)*wmax[max(k,h)][lim-1]);
    for (int q=0;q<lim;q++)
        share[q]=q<k ? 0 : up(unit*A*q*(q-1),A*q*(q-1)+B*k*(k-1));
    for (int q=0;q<lim;q++) for (int h=1;h<lim/(k-1)+1;h++) {
        Int delta=0;
        if (q>=k) for (int i=1;i<=(q+1)/2;i++) {
            int left=i-1>=k ? i-2 : 0;
            int right=q-i>=k ? q-i-1 : 0;
            Int w=max(share[q],share[i]+share[q+1-i]);
            delta=max(delta,h*w-(q-1-left-right)*rate(h));
        }
        correction[q][h]=delta;
    }
}

Int weighted(int b,int N) {
    int h=(N-1)/(k-1);
    Int total=0;
    for (int d=1;d*(k-1)<b;d++) {
        int u=b/d, r=b%d, q=u+(r!=0);
        int lines=u>=k ? d : r;
        int edges=u>=k ? b-d : r*(q-1);
        auto price=[&](int cap,int count,Int extra) {
            return min(count*rate(cap)+extra,wmax[k][lim-1]*count*cap);
        };
        auto all=[&](int cap) {
            return price(cap,edges,max(correction[q][cap],correction[u][cap]));
        };
        Int best=all(h);
        for (int p=k;p<h && p<=3*sqroot[N];p++) {
            Int other=wmax[k][q]+((N-1)/p)*wmax[p+1][q];
            Int heavy=0;
            for (int t=max(k,u);t<=q;t++)
                heavy=max(heavy,price(h,t-1,correction[t][h])+(edges-t+1)*other);
            best=min(best,max(all(p),heavy));
        }
        total+=best+exc[d][min(lines,N)]*share[q];
    }
    return total;
}

// Upper bound for rows with penultimate site at most m.
// Each step only uses the first min(b,m+d) positions.
vector<int> confined(int b,int N) {
    vector<int> f(b);
    for (int m=k-1;m<b;m++) {
        int cost=0;
        for (int d=1;d*(k-1)<b && d*(k-2)<m;d++) {
            int size=min(b,m+d), u=size/d, r=size%d;
            int g=marks(u)*(d-r)+marks(u+1)*r;
            bool private_side=size+d<=b;
            int H=private_side ? N/k : (N-1)/(k-1);
            int Z=min(H,private_side ? sqroot[N] : 1+sqroot[N-k+1]);
            int fmax=1+(size>(2*k-2)*d);
            cost+=min(H*g,Z*g+H*fmax);
            if (!private_side) cost+=exc[d][min({N,d,b-(k-1)*d})];
        }
        f[m]=cost;
    }
    // A larger m also bounds every smaller m.
    for (int i=b-2;i>=0;i--) f[i]=min(f[i],f[i+1]);
    return f;
}

int pivot_loss(const vector<int>& x,const vector<int>& y,int c) {
    int n=int(x.size()+y.size()), j=int(y.size());
    int area=0, answer=n*n;
    for (int v=1;v<=int(x.size());v++) {
        while (j && x[v-1]+y[j-1]>=c) --j;
        area+=j;
        answer=min(answer,(n+1)*(n+1)/4-v*(n+1-v)+area-3);
    }
    return answer;
}

int need(int n) {
    int count=n*(n-1)/2+2-(n-1-(3*n+2)/10);
    for (int d=1;2*d<n;d++) {
        int q=1+(n-1)/d;
        count-=(q+1)*(q+1)/4-3;
    }
    return count;
}

// Test every possible counted size via decreasing upper endpoints.
// The loss at the lower endpoint is safe for the entire range.
int bound(int a,int b,int target, int v) {
    int base=need(a+b);
    if (min(a,b)<k) return base+6;
    int top=v;
    if (base+6-top>=target) return base+6-top;
    auto x=confined(a,b),y=confined(b,a);
    top=min({top,x.back(),y.back()});
    auto loss=[&](int c) {
        return max({6,min(pivot_loss(x,y,c),pivot_loss(y,x,c))});
    };
    int answer=base+6;
    while (top>0 && base+6-top<target) {
        int lo=max(1,top-(top-base-6+target)/4);
        while (lo<top && base+loss(lo)-top<target) lo+=(top-lo)/2+1;
        answer=min(answer,base+loss(lo)-top);
        if (answer<target) return answer;
        top=lo-1;
    }
    return min(answer,base+6-top);
}



Int left_weight[lim][lim];
int scan(int length,int divisor) {
    int count=0, failures=0, worst=lim*lim, wn=0, wa=0;
    k=length;
    auto ratio=[](int n,int a) {
        if (k==5) return 1;
        return 50*a<=21*n ? 3 : 1;
    };
    for (int r : {1,3}) {
        if (k==5 && r!=1) continue;
        prices(r,1);
        for (int n=13;n<lim;n++) for (int a=k;2*a<=n;a++)
            if (ratio(n,a)==r) left_weight[n][a]=weighted(a,n-a);
        prices(1,r);
        for (int n=13;n<lim;n++) for (int a=1;2*a<=n;a++) {
            if (ratio(n,a)!=r) continue;
            int target=n*n/divisor+1;
            int top=a<k ? 0 : int((left_weight[n][a]+weighted(n-a,a))/unit);
            int v=bound(a,n-a,target,top);
            ++count;
            if (v<target) {
                if (++failures<=3) cout<<"failed "<<n<<" "<<a<<" "<<v<<" vs "<<target<<endl;
                if (v-target<worst) {worst=v-target; wn=n; wa=a;}
            }
        }
    }
    cout<<"k="<<k<<" cuts="<<count<<" failures="<<failures;
    if (failures) cout<<" worst="<<worst<<" at "<<wn<<" "<<wa;
    cout<<endl;
    return failures || count!=143226;
}

int main() {
    prepare();
    int failed=scan(4,500);
    failed+=scan(5,100);
    return failed ? EXIT_FAILURE : EXIT_SUCCESS;
}
