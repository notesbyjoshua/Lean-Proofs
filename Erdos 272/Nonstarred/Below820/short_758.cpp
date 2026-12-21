// Scalar comparison for s <= 38. Based on Cutoff820/AllOrders/all820/direct.cpp.
// The two cases distinguish a = r from a < r throughout the calculation.
#include <algorithm>
#include <cassert>
#include <cmath>
#include <iostream>
#include <numeric>
#include <vector>
using namespace std;
using I = long long;

I root(I x) {
    assert(x >= 0);
    I a = sqrtl(x);
    while (a*a > x) --a;
    while ((a+1)*(a+1) <= x) ++a;
    return a;
}

I tri(I a) { return a > 0 ? a*(a+1)/2 : 0; }
I S(I n, I k) { return tri(n-k+1)-tri(n/2-k+1)-tri((n-1)/2-k+1); }

I cut(I n, I p, I w) {
    I a = p-w*(n+1-w);
    return 2*w >= n+1 || a <= 0 ? n : n-2*w-root(4*a-1);
}

// Rows of size at least m and deficit at most u, given p long intervals.
I low(I n, I m, I u, I p) {
    if (m < 2*u+2) return n*n*n;  // Caller always takes min with the current count.
    I k = m-u, total = 0;
    assert(0 <= p && p <= S(n,m));
    for (I d = 1; d*(k-1) < n; ++d) {
        I t = 2;
        for (I q = 2; q <= u+1; ++q)
            if (d%q == 0) t = max(t, 2+u/(q-1));
        I T = (n+d-1)/d, b = min(d,n-(k-1)*d);
        I c = (T-t+1)/(k-t+1), f = min(c,2+(t-2)/(k-t+1));
        I X = n, v = T;

        // Invert the interval stock on the union of exterior-forcing intervals.
        I l = max({m,t*d,n-(k-t)*d}), pl = p-S(n,m)+S(n,l);
        if (pl > 0) {
            I lo = l, hi = n;
            while (lo < hi) {
                I mid = (lo+hi)/2;
                if (S(mid,l) >= pl) hi = mid;
                else lo = mid+1;
            }
            assert(S(lo-1,l) < pl && pl <= S(lo,l));
            X = n-lo;
            v = X ? min(T,1+(X+d-1)/d) : 0;
        }
        // Fiber.upper_cut. Both alternatives have to be covered.
        l = max(m,t*d);
        pl = p-S(n,m)+S(n,l);
        I w = (t-1)*d, rp = (k-t)*d+1;
        if (k >= 2*t-1 && pl > 0) {
            I bound = cut(n,pl,w);
            if (4*pl <= (n+1-rp)*(n+1-rp)) {
                I Q = pl-w*(n-rp-w), j = Q <= 0 ? 0 : (root(8*Q-1)-1)/2;
                assert(Q <= 0 || (tri(j+1) >= Q && tri(j) < Q));
                bound = max(bound,Q <= 0 ? n : n-w-j);
            }
            X = min(X,bound);
        }
        assert(X >= 0 && k >= t && T >= k && b > 0);
        // FiniteAssembly.restrictedCap and FiniteLow.splitCap.
        I gamma = min(b*c,(n-(t-1)*d)/(k-t+1));
        auto restricted = [&](I a, I lines, I loss) -> I {
            if (!a || !lines) return 0;
            I g = min(gamma,lines*c), z = f*a;
            I D = 2*min((u-loss)*z,(u-loss)*a+(t-1)*g)+u*(g-1);
            I y = 2*z-1+D;
            return min({lines*c*a,c*a+D,max(z,(y+root(y*y-4*z*(z-1)))/2)});
        };
        I z = min(X,v+u);
        auto removal = [&](I lines) {
            return min(c*lines*X,f*X+restricted(z,lines,0));
        };
        total += min(removal(b),max(restricted(z,b,0),
                     removal(1)+restricted(min(X,v),b-1,1)));
    }
    return total;
}

I fees[39][8], correction[8][819];
void init() {
    for (int i = 7; i <= 38; ++i)
        for (int j = 1; j <= 7; ++j) {
            cin >> fees[i][j];
            assert(cin && fees[i][j] > 0 && fees[i][j] >= fees[i][j-1]);
        }
    // FiberCorrection.refinedCorrection with the largest board span.
    vector<int> pf[819];
    int phi[819];
    iota(phi,phi+819,0);
    for (int p = 2; p <= 818; ++p)
        if (pf[p].empty())
            for (int i = p; i <= 818; i += p) {
                pf[i].push_back(p);
                phi[i] -= phi[i]/p;
            }
    for (int g = 2; g <= 818; ++g)
        for (int b = 2; b <= g; ++b) if (g%b == 0) {
            I rho = find(pf[g].begin(),pf[g].end(),pf[b][0])-pf[g].begin();
            bool full = pf[b].size() > 1 && (g/b)%pf[b][0] != 0;
            for (I j = 2; j <= 7; ++j) {
                I e = j*rho-phi[b]-(full ? j : 0);
                for (int p : pf[b]) if (p != pf[g][0])
                    e += min(2*j,(818LL-g)*(b/p)/g);
                correction[j][g] += max(0LL,e);
            }
        }
}

I nonunit(I n, I r) {
    I sum = 0;
    for (I d = 2; d*(r-1) < n; ++d) sum += S((n-1)/d+1,r);
    return sum;
}

I extra(I n, I r) {
    I best = 0;
    for (I g = 1; g < n; ++g) {
        I y = 0;
        for (I t = 1; t <= r-2; ++t) if (g%t == 0) y += tri(r-t-1)-(t == 1);
        best = max(best,y);
    }
    return best;
}

I check(I n) {
    const I goal = tri(n-1)-1;
    I checks = 0, E[8][39] = {};
    for (int j = 2; j <= 7; ++j) {
        vector<I> v;
        for (int g = 1; g < n; ++g) {
            v.push_back(correction[j][g]);
            if (2*g < n) v.push_back(correction[j][g]);
        }
        sort(v.rbegin(),v.rend());
        for (int i = 1; i <= 38; ++i) E[j][i] = E[j][i-1]+v[i-1];
    }
    for (I r = 4; r <= 38; ++r) for (I shorter : {0,1}) {
        I G = nonunit(n,r)+shorter*extra(n,r);
        I P = min(S(n,4),S(n,r)+shorter*tri(r-2));
        for (I s = r; s <= 38; ++s) {
            I W[8] = {};
            for (int q = 1; q <= 7; ++q)
                for (I i = 0; i < r-shorter; ++i) {
                    I t = i ? r-1 : s;
                    W[q] += t*(n-i-2)-tri(t-1)+E[q][t];
                }
            for (I p = max(0LL,goal+1-G-W[1]); p <= P; ) {
                I C = W[1], u = max(0LL,root(4*p)-1);
                I triples = n*(n-1)*(n-2)/6;
                I T = min(triples-(n-1)*(n-1)/4,
                          (12*triples+(u+1)*(u+1)*(u+1)+12*u*n+2*n-12*u*p)/12);
                assert(T >= 0);
                if (r >= 7) for (int stage : {0,1}) {
                    I m = stage ? s : r;
                    I X = stage ? s*(n-2)-tri(s-1) : shorter*n;
                    I pp = max(0LL,p-(stage ? S(n,4)-S(n,s) : shorter*tri(r-2)));
                    I count = 0, refund = 0;
                    for (int j = 1; j <= 7 && C+G+P > goal; ++j) {
                        if (j > 1) {
                            I cap = min(C,low(n,m,j-1,pp));
                            count += cap;
                            refund += cap*(fees[m][j]-fees[m][j-1]);
                        }
                        C = min({C,(W[j]+count+X*(j-1))/j,X+(T+refund)/fees[m][j]});
                    }
                }
                I end = min(P,goal-G-C);
                if (end < p) {
                    cerr << "Uncovered n r s p shorter " << n << ' ' << r << ' '
                         << s << ' ' << p << ' ' << shorter << endl;
                    exit(1);
                }
                ++checks;
                p = end+1;
            }
        }
    }
    return checks;
}

int main() {
    init();
    I total = 0;
    for (I n = 758; n <= 819; ++n) total += check(n);
    cout << "Small omitter intervals checked " << total << endl;
}
