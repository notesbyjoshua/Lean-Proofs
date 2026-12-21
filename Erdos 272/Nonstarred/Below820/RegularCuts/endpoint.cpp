// Endpoint lemma, 13 <= n <= 46. No family generation or recursion.
#include <algorithm>
#include <cstdint>
#include <iostream>
#include <utility>
#include <vector>
using namespace std;

using Mask = uint64_t;
struct Trace {
    Mask bits;
    int step, first, last;
    auto key() const { return make_pair(__builtin_popcountll(bits), bits); }
};
using List = vector<Trace>;

constexpr int limit = 45;
long long evaluations, cases, direct, few, rejectedH, rejectedT;

int price(int N, const List& H, const List& T) {
    ++evaluations;
    int depth[limit+1][limit+1] = {}, start[limit+1][limit+1] = {};
    for (auto [a,d,x,y] : H)
        for (int i=x; i<=y; i+=d) ++depth[d][i];
    int bound = 0;
    for (auto [a,d,x,y] : T) {
        if (d == 0) { ++bound; continue; }
        // A prefix of the positive multiples of d uses just its final edge.
        start[d][y] = max(start[d][y], x == d ? y-d : x);
    }
    for (int d=1; d<N; ++d) {
        int separate = 0, joint = 0;
        for (int x=1; x<=min(d,N-d); ++x) {
            int end = x, height = depth[d][x], packing = 0;
            for (int y=x+d; y<=N; y+=d) {
                height = max(height,depth[d][y]);
                if (start[d][y] >= end) {
                    ++packing;
                    end = y;
                }
            }
            separate += packing;
            joint = max(joint,height+packing);
        }
        bound += max(separate,joint);
    }
    return bound;
}

// Intersection of rows containing the endpoint 0 must be a prefix on a grid.
// A row remains available when testing itself.
bool rooted(Mask a, Mask b) {
    Mask common = a & b;
    if (a == b || !common) return true;
    int step = __builtin_ctzll(common);
    for (int x=step; common; x+=step) {
        if (x > limit || !(common & (Mask(1)<<x))) return false;
        common ^= Mask(1)<<x;
    }
    return true;
}

List restrict_to(const List& rows, Mask test, bool both_rooted=false) {
    List kept;
    kept.reserve(rows.size());
    for (auto row : rows)
        if (both_rooted ? rooted(test,row.bits) : bool(test & row.bits))
            kept.push_back(row);
    return kept;
}

bool exclude(int N, List H, List T, Mask B) {
    const int target = N*(N+1)/2+1;
    ++cases;
    if (price(N,H,T) <= target) { ++direct; return true; }
    for (;;) {
        for (int i=1; i<=N; ++i) if ((B>>i)&1) {
            int off = 0;
            for (auto a : H) off += !((a.bits>>i)&1);
            for (auto a : T) off += !((a.bits>>i)&1);
            if (off < 4) { ++few; return true; }
        }
        List kept;
        int removed = 0;
        for (auto row : H) {
            Mask a = row.bits;
            if (price(N,restrict_to(H,a),restrict_to(T,a)) > target) {
                kept.push_back(row);
                continue;
            }
            ++rejectedH;
            if (a == B) return true;
            // Recheck the full upper bound after every four deletions.
            if (++removed % 4 == 0) {
                List upper = kept;
                upper.insert(upper.end(), H.begin()+kept.size()+removed, H.end());
                if (price(N,upper,T) <= target) return true;
            }
        }
        if (kept.size() != H.size()) {
            H.swap(kept);
        } else {
            kept.clear();
            for (auto row : T) {
                Mask a = row.bits;
                if (price(N,restrict_to(H,a),restrict_to(T,a,true)) > target)
                    kept.push_back(row);
                else ++rejectedT;
            }
            if (kept.size() == T.size()) return false;
            T.swap(kept);
        }
        if (price(N,H,T) <= target) return true;
    }
}

int main() {
    for (int N=12; N<=limit; ++N) {
        List board;
        for (int d=1; d<N; ++d) for (int x=1; x+d<=N; ++x) {
            Mask a = Mask(1)<<x;
            for (int y=x+d; y<=N; y+=d) {
                a |= Mask(1)<<y;
                board.push_back({a,d,x,y});
            }
        }
        List traces = board;
        for (int x=1; x<=N; ++x) traces.push_back({Mask(1)<<x,0,x,x});
        sort(board.begin(),board.end(),[](Trace a, Trace b){ return a.key()<b.key(); });
        for (auto B : board) {
            if (B.key().first > (N+1)/2) break;
            List possible;
            for (auto row : board)
                if (row.key() >= B.key() && (row.bits & B.bits)) possible.push_back(row);
            if (!exclude(N,possible,restrict_to(traces,B.bits),B.bits)) {
                cerr << "Unresolved order " << N+1 << ", witness " << B.bits << endl;
                return 1;
            }
        }
    }
    cout << "Shortest witnesses " << cases << ", direct " << direct
         << ", few omitters " << few << ", bound evaluations " << evaluations
         << ", discarded H " << rejectedH << ", discarded T " << rejectedT << endl;
}
