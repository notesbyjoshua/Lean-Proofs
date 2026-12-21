// Four sites hit at least twice. See FourSites.md. Board 0,...,n-1.
#include <algorithm>
#include <cstdint>
#include <iostream>
#include <numeric>
#include <vector>
using namespace std;

using Mask = uint64_t;
using List = vector<Mask>;
Mask bit(int i) { return Mask(1) << i; }
int sizeOf(Mask x) { return __builtin_popcountll(x); }
bool inside(Mask x, Mask y) { return (x & y) == x; }
Mask grid(int a, int b, int d) {
    Mask s = 0;
    for (int i=a; i<=b; i+=d) s |= bit(i);
    return s;
}
bool prime(int p) {
    for (int j=2; j*j<=p; ++j) if (p%j==0) return false;
    return p>=2;
}
int n, goal, w[4], extra[128][128];
int stock(int d) { int q=1+(n-1)/d; return (q+1)*(q+1)/4-1; }
void prepare() {
    for (int g=1; g<128; ++g)
        for (int t=1; t<128; ++t) {
            int m=gcd(g,t), v=-1;
            for (int j=1; j<=m; ++j) if (m%j==0) ++v;
            for (int j=2; j<=m; ++j) while (m%j==0) { m/=j; --v; }
            extra[g][t]=extra[g][t-1]+v;
        }
}
int ordinary() { // excess over 6(n-2), including the crooked rows
    int best=0;
    for (int v=w[1]; v<=w[2]; ++v) {
        int s=0;
        for (int i=0; i<4; ++i) for (int j=i+1; j<4; ++j) {
            int x=w[i], y=w[j], a=min(v,x), b=max(v,y);
            int l=a-(i?w[i-1]:-1), r=(j==3?n:w[j+1])-b;
            if (l<=0 || r<=0) continue;
            int e=extra[y-x][x]+extra[y-x][n-1-y];
            s+=max(0,min(l*r,(l-1)*(r-1)+2-b+a+e));
        }
        best=max(best,s);
    }
    return best;
}
int nonunit() {
    int s=0;
    for (int d=2; d<n; ++d) {
        int t=0;
        for (int x:w) for (int y:w) if (x<y && (y-x)%d==0)
            t+=(x/d+1)*((n-1-y)/d+1);
        s+=min(t,stock(d));
    }
    return s;
}

using Indices=vector<int>;
struct Catalogue {
    Mask W=0;
    List triples, left;
    int keys;
    vector<Indices> edges;
    Indices mate, seen;
    Catalogue(Mask pair) {
        for (int x:w) W|=bit(x);
        auto eligible=[&](Mask a) {return sizeOf(W&a)>=2 && (!pair || (a&pair));};
        for (int x=0; x<n; ++x) for (int y=x+1; y<n; ++y)
            for (int z=y+1; z<n; ++z) {
                Mask t=bit(x)|bit(y)|bit(z);
                if (eligible(t) && y-x!=z-y) triples.push_back(t);
            }
        for (int x:w) for (int y:w) if (x<y && eligible(bit(x)|bit(y))) {
            int g=y-x;
            for (int d=1; d<g; ++d) for (int p=2; p*d<=g; ++p) {
                int k=d*p;
                if (g%k || !prime(p)) continue;
                Mask base=grid(x,y,d);
                if (sizeOf(base&W)==2)
                    for (int z:{x-k,y+k}) if (0<=z && z<n) left.push_back(base|bit(z));
                for (int q=p+1; k*q<=g; ++q) if (g%(k*q)==0 && prime(q)) {
                    Mask m=grid(x,y,k)|grid(x,y,d*q);
                    if (sizeOf(m&W)==2) left.push_back(m);
                }
            }
        }
        keys=left.size();  // retain duplicate masks for distinct keys
        for (int d=1; d<n; ++d) for (int x=0; x<n; ++x)
            for (int y=x+d; y<n; y+=d) {
                Mask a=grid(x,y,d);
                if (eligible(a) && (pair || y>x+d)) left.push_back(a);
            }
        for (Mask m:left) {
            edges.emplace_back();
            for (int j=0; j<int(triples.size()); ++j)
                if (inside(triples[j],m)) edges.back().push_back(j);
        }
    }
    bool augment(int i,int mark,Mask occupied) {
        for (int j:edges[i]) if (seen[j]!=mark && !inside(triples[j],occupied)) {
            seen[j]=mark;
            if (mate[j]<0 || augment(mate[j],mark,occupied)) {
                mate[j]=i;
                return true;
            }
        }
        return false;
    }
    // A partial matching suffices. Early exits only give looser upper bounds.
    int price(const Indices& active, Mask occupied=0) {
        int s=active.size();
        for (Mask t:triples) if (!inside(t,occupied)) ++s;
        if (s<=goal-1) return s;
        if (int(active.size())>goal) return s;
        mate.assign(triples.size(),-1);
        seen.assign(triples.size(),-1);
        for (int i:active) {
            if (augment(i,i,occupied)) --s;
            if (s<goal) break;
        }
        return s;
    }
    bool check(Mask pair);
};

int cases, singles, failed, maxK, maxRows, maxColors;
bool ap(Mask a) {
    if (!a) return false;
    int x=__builtin_ctzll(a);
    if (a==bit(x)) return true;
    int d=__builtin_ctzll(a^bit(x))-x;
    return grid(x,63-__builtin_clzll(a),d)==a;
}

// Put mutually incompatible rows in one class.
int color(const List& rows) {
    vector<List> classes;
    for (Mask a:rows) {
        size_t j=0;
        while (j<classes.size() && any_of(classes[j].begin(),classes[j].end(),
                [a](Mask b) {return ap(a&b);})) ++j;
        if (j==classes.size()) classes.emplace_back();
        classes[j].push_back(a);
    }
    return classes.size();
}
bool Catalogue::check(Mask pair) {
    Indices active(left.size());
    iota(active.begin(),active.end(),0);
    // Discard genuine candidates impossible in a violation.
    while (price(active)>goal) {
        Indices keep;
        for (int i:active) {
            if (i<keys) {keep.push_back(i); continue;}
            Indices h;
            for (int j:active) if (j<keys || (left[j]&left[i])) h.push_back(j);
            if (price(h,left[i])>goal) keep.push_back(i);
        }
        if (keep.size()==active.size()) break;
        active.swap(keep);
    }
    if (price(active)<=goal) return true;
    ++singles;
    if (n>20) return false;
    // Force a genuine interval with at most five exterior sites.
    int k=0;
    for (; k<=5; ++k) {
        Indices h;
        for (int i:active) if (i<keys || sizeOf(left[i])<n-k) h.push_back(i);
        if (price(h)<=goal) break;
    }
    if (k>5) return false;
    maxK=max(maxK,k);
    for (int ii:active) if (ii>=keys && sizeOf(left[ii])>=n-k) {
        Mask g=left[ii], ext=(bit(n)-1)^g;
        Indices live;
        List rows;
        for (int i:active) if (i<keys || (left[i]&g)) {
            live.push_back(i);
            if (i>=keys) rows.push_back(left[i]);
        }
        List traces;
        for (int x=0; x<n; ++x) if (g&bit(x)) {
            traces.push_back(bit(x));
            for (int d=1; x+d<n; ++d) for (int y=x+d; y<n; y+=d)
                if (inside(grid(x,y,d),g)) traces.push_back(grid(x,y,d));
        }
        for (Mask t:traces) for (Mask e=ext; e; e=(e-1)&ext) {
            Mask b=t|e;
            if (ap(b) || sizeOf(b&W)<2 || (pair && !(pair&b))) continue;
            Indices h;
            for (int i:live) if (i<keys || ap(left[i]&b)) h.push_back(i);
            // Pay for b separately. All private triples inside b are unavailable.
            if (price(h,b)+1>goal) rows.push_back(b);
        }
        maxRows=max(maxRows,int(rows.size()));
        int bound=color(rows);
        maxColors=max(maxColors,bound);
        if (bound>goal) return false;
    }
    return true;
}
bool four() {
    if (!Catalogue(0).check(0)) return false;
    for (int x:w) for (int y:w) if (x<y) {
        Mask p=bit(x)|bit(y);
        if (!Catalogue(p).check(p)) return false;
    }
    return true;
}
int main() {
    prepare();
    int total=0, residual=0;
    cout<<"n placements residual maxExterior maxRows maxColors"<<endl;
    for (n=13; n<=127; ++n) {
        goal=n*(n-1)/2-1;
        int crude=6*(n-2)+3;
        for (int d=1; 2*d<n; ++d) crude+=stock(d)-2;
        if (crude<=goal) continue;
        cases=singles=failed=maxK=maxRows=maxColors=0;
        for (int a=1; a<n; ++a) for (int b=1; a+b<n; ++b)
            for (int c=a; a+b+c<n; ++c) {
                int sum=6*(n-2);
                for (int d=1; d<n; ++d)
                    if (!(a%d && b%d && c%d && (a+b)%d && (b+c)%d && (a+b+c)%d))
                        sum+=stock(d);
                if (sum<=goal) continue;
                for (int t=0; t+a+b+c<n; ++t) {
                    w[0]=t; w[1]=t+a; w[2]=t+a+b; w[3]=t+a+b+c;
                    int bound=nonunit()+6*(n-2);
                    if (bound+stock(1)<=goal || bound+ordinary()<=goal) continue;
                    ++cases;
                    if (n>63 || !four()) {
                        ++failed;
                        if (failed<=2) cerr<<n<<" "<<t<<" "<<a<<" "<<b<<" "<<c<<endl;
                    }
                }
            }
        if (failed) return 1;
        if (cases) cout<<n<<" "<<cases<<" "<<singles<<" "<<maxK<<" "<<maxRows<<" "<<maxColors<<endl;
        total+=cases;
        residual+=singles;
    }
    cout<<"passed 13 through 127, placements "<<total<<", residual "<<residual<<endl;
}
