// Bounds on AP catalogues for a regular interval with two exterior sites.
// Coordinates on the interval are 1,...,N. The input limits refer to N, not n.
#include <algorithm>
#include <cstdint>
#include <cstdlib>
#include <iostream>
#include <tuple>
#include <vector>
using namespace std;

using Mask = unsigned __int128;
constexpr int limit = 77;
constexpr Mask bit(int i) { return Mask(1)<<i; }
int size_of(Mask a) {
    return __builtin_popcountll(uint64_t(a)) + __builtin_popcountll(uint64_t(a>>64));
}
int least(Mask a) { // called only for nonzero masks
    return uint64_t(a) ? __builtin_ctzll(uint64_t(a)) : 64+__builtin_ctzll(uint64_t(a>>64));
}

enum { H, X, Y, C };
struct Row {
    Mask board, full;
    int label, step, first, last;
    int size() const { return size_of(board); }
    auto key() const { return make_tuple(size(),label,board); }
};
using List = vector<Row>;

int N, root[3], target, s;
long long checks, witnesses, direct, splits[3];

bool compatible(const Row& a, const Row& b) {
    if (a.full == b.full) return true;
    if (!(a.label & b.label)) return (a.board & b.board) != 0;
    Mask common = a.full & b.full;
    int x = least(common);
    common ^= bit(x);
    if (!common) return true;
    int d = least(common)-x;
    for (int i=x+d; common; i+=d) {
        if (i>N+2 || !(common & bit(i))) return false;
        common ^= bit(i);
    }
    return true;
}

int price(const List& rows) {
    ++checks;
    // One cell per (step, site). The largest possible depth is < 2^16.
    struct Cell { uint16_t depth; uint8_t left[3]; };
    Cell data[(limit+1)*(limit+1)];
    fill_n(data,N*(N+1),Cell{});
    int pairs[3]={}, both=0;
    bool empty=false;
    Mask minima=0;
    for (auto [board,full,k,d,x,y] : rows) {
        if (k==C) {
            if (board) { ++both; minima |= bit(x); }
            else empty=true;
        } else if (!d) {
            ++pairs[k];
        } else if (k==H) {
            for (int i=x; i<=y; i+=d) ++data[d*(N+1)+i].depth;
        } else {
            // Shorten the assignment for a genuine rooted progression.
            if (root[k]>N && y==root[k]-d) y=x+d;
            if (root[k]==0 && x==d) x=y-d;
            auto& a=data[d*(N+1)+y].left[k];
            a=max(int(a),x);
        }
    }
    int total=max({pairs[X],pairs[Y],(pairs[X] && pairs[Y]) ? 2 : 0});
    total=min(total,max(2,s));
    if (N>=40) total+=N+1;
    else total+=empty+(root[X]==0 ? min(N,both) : size_of(minima));
    for (int d=1; d<N; ++d) {
        const auto* line=data+d*(N+1);
        int px=0, py=0, joint=0;
        for (int x=1; x<=min(d,N-d); ++x) {
            int h=line[x].depth, u=x, v=x, a=0, b=0;
            for (int y=x+d; y<=N; y+=d) {
                h=max(h,int(line[y].depth));
                if (line[y].left[X]>=u) { ++a; u=y; }
                if (line[y].left[Y]>=v) { ++b; v=y; }
            }
            px+=a;
            py+=b;
            joint=max(joint,h+a+b);
        }
        int cap=s*(1+(2*d<N))+(N-1)/d-1;
        total+=max({min(px,cap),min(py,cap),joint});
    }
    return total;
}

List restrict_to(const List& rows, const Row& test) {
    List kept;
    kept.reserve(rows.size());
    for (const auto& a : rows) if (compatible(test,a)) kept.push_back(a);
    return kept;
}

bool supported(const List& rows, const Row& B) {
    if (B.label==H) return true;
    for (const auto& a : rows) if (a.label==X && a.size()<=s) return true;
    return false;
}

bool exclude(List rows, const Row& B, int depth) {
    while (true) {
        if (!supported(rows,B) || price(rows)<=target) return true;
        for (Mask m=(N>=40 ? 0 : B.full); m; m&=m-1) {
            int count=0;
            Mask site=bit(least(m));
            for (const auto& a : rows) if (!(a.full & site) && ++count==4) break;
            if (count<4) return true;
        }
        List kept;
        int removed=0;
        for (const auto& a : rows) {
            auto candidates=restrict_to(rows,a);
            if (supported(candidates,B) && price(candidates)>target) {
                kept.push_back(a);
                continue;
            }
            if (a.full==B.full) return true;
            if (++removed%8==0) {
                List upper=kept;
                upper.insert(upper.end(),rows.begin()+kept.size()+removed,rows.end());
                if (price(upper)<=target) return true;
            }
        }
        if (!removed) break;
        rows.swap(kept);
    }
    if (N>=40 || !depth) return false;
    ++splits[depth];
    int site=1, best=int(rows.size())+1;
    for (int i=1; i<=N; ++i) {
        int count=0;
        for (const auto& a : rows) count+=!(a.board & bit(i));
        if (count<best) { best=count; site=i; }
    }
    int possible=0;
    for (const auto& a : rows) if (!(a.board & bit(site))) {
        if (!exclude(restrict_to(rows,a),B,depth-1) && ++possible==4) return false;
    }
    return true;
}

bool run(int orientation) {
    root[X]=orientation==1 ? 0 : (orientation==0 ? N+2 : N+1);
    root[Y]=orientation==2 ? N+2 : N+1;
    target=(N+2)*(N+1)/2+1;
    List tests, others;
    auto add=[&](Mask a,int k,int d,int x,int y) {
        if (N>=40 && k==C) return;
        Mask full=a;
        if (k&X) full|=bit(root[X]);
        if (k&Y) full|=bit(root[Y]);
        ((k&X) ? others : tests).push_back({a,full,k,d,x,y});
    };
    add(0,C,0,0,0);
    for (int i=1; i<=N; ++i) for (int k=X; k<=C; ++k) add(bit(i),k,0,i,i);
    for (int d=1; d<N; ++d) for (int i=1; i+d<=N; ++i) {
        Mask a=bit(i);
        for (int j=i+d; j<=N; j+=d) {
            a|=bit(j);
            for (int k=H; k<=C; ++k) add(a,k,d,i,j);
        }
    }
    auto order=[](const Row& a,const Row& b){return a.key()<b.key();};
    sort(tests.begin(),tests.end(),order);
    sort(others.begin(),others.end(),order);
    for (size_t j=0; j<tests.size(); ++j) {
        const auto& B=tests[j];
        s=B.size();
        if (s>(N+1)/2) break;
        if ((N>=52 && s>6) || (N>=66 && s>3)) break;
        ++witnesses;
        List rows;
        for (size_t k=j; k<tests.size(); ++k)
            if (compatible(tests[k],B)) rows.push_back(tests[k]);
        for (const auto& a : others) if (compatible(a,B)) rows.push_back(a);
        if (price(rows)<=target) { ++direct; continue; }
        if (!exclude(rows,B,2)) {
            cerr<<"Unresolved N="<<N<<" orientation="<<orientation<<" witness="<<j<<endl;
            return false;
        }
    }
    return true;
}

int main(int argc,char** argv) {
    int lo=argc==3 ? atoi(argv[1]) : 11;
    int hi=argc==3 ? atoi(argv[2]) : limit;
    if ((argc!=1 && argc!=3) || lo<11 || hi>limit || lo>hi) return 2;
    for (N=lo; N<=hi; ++N) {
        for (int k=0; k<3; ++k) if (!run(k)) return 1;
        cout<<N<<" cumulative "<<witnesses<<" direct "<<direct<<" checks "<<checks
            <<" splits "<<splits[2]<<" "<<splits[1]<<endl;
    }
}
