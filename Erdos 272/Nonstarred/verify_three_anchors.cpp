#include <algorithm>
#include <array>
#include <cassert>
#include <chrono>
#include <iostream>
#include <numeric>
#include <vector>

using std::vector;

vector<vector<int>> divisors(int ceiling) {
    vector<vector<int>> ds(ceiling + 1);
    for (int d = 1; d <= ceiling; ++d)
        for (int m = d; m <= ceiling; m += d)
            ds[m].push_back(d);
    return ds;
}

int ap_cap(int n) {
    int result = 0;
    for (int d = 1; 2*d < n; ++d) {
        int extent = (n-1)/d + 2;
        result += extent*extent/4 - 3;
    }
    return result;
}

int progression_count(int n, int a, int b, const vector<int>& ds, bool pair) {
    int result = 0;
    for (int d : ds)
        result += ((a-1)/d + 1)*((n-b)/d + 1);
    return result - pair;
}

int incomparable_count(const vector<int>& ds) {
    int total = 0;
    for (int d : ds)
        for (int e : ds)
            total += d < e && e % d != 0;
    return total;
}

vector<int> witnesses(int n, int a, int b, const vector<int>& ds) {
    const int gap = b-a, base = n+1;
    vector<int> result;
    auto add = [&](int x, int y, int z) {
        std::array<int, 3> xs{x,y,z};
        std::sort(xs.begin(), xs.end());
        if (xs[0] != xs[1] && xs[1] != xs[2] && xs[1]-xs[0] != xs[2]-xs[1])
            result.push_back((xs[0]*base + xs[1])*base + xs[2]);
    };
    for (int z = 1; z <= n; ++z) add(a,b,z);
    for (int d : ds) {
        if (d == gap) break;
        for (int z = a-d; z >= 1; z -= d)
            if (std::gcd(gap, a-z) > d) add(a,a+d,z);
        for (int z = b+d; z <= n; z += d)
            if (std::gcd(gap, z-a) > d) add(a,a+d,z);
    }
    for (int d : ds)
        for (int e : ds)
            if (d < e && e % d != 0) add(a,a+d,a+e);
    std::sort(result.begin(), result.end());
    result.erase(std::unique(result.begin(), result.end()), result.end());
    return result;
}

vector<int> witness_union(const vector<int>& a, const vector<int>& b, const vector<int>& c) {
    auto i = a.begin(), j = b.begin(), k = c.begin();
    vector<int> result;
    while (i != a.end() || j != b.end() || k != c.end()) {
        const int sentinel = 1 << 30;
        int x = std::min({i == a.end() ? sentinel : *i,
                          j == b.end() ? sentinel : *j,
                          k == c.end() ? sentinel : *k});
        if (i != a.end() && *i == x) ++i;
        if (j != b.end() && *j == x) ++j;
        if (k != c.end() && *k == x) ++k;
        result.push_back(x);
    }
    return result;
}

int matched_conflicts(int n, int a, int b, int c, int ap_total,
                      const vector<int>& witnesses, int needed) {
    const int base = n+1;
    vector<std::array<int, 3>> points;
    for (int code : witnesses)
        points.push_back({code/(base*base), code/base%base, code%base});
    vector<vector<int>> neighbors;
    for (int d = 1; 2*d < n; ++d)
        for (int first = 1; first+2*d <= n; ++first)
            for (int last = first+2*d; last <= n; last += d) {
                auto contains = [&](int x) {
                    return first <= x && x <= last && (x-first)%d == 0;
                };
                if (contains(a)+contains(b)+contains(c) < 2) continue;
                neighbors.emplace_back();
                for (int i = 0; i < static_cast<int>(points.size()); ++i)
                    if (contains(points[i][0]) && contains(points[i][1]) && contains(points[i][2]))
                        neighbors.back().push_back(i);
            }
    assert(static_cast<int>(neighbors.size()) == ap_total);
    std::stable_sort(neighbors.begin(),neighbors.end(),[](const auto& x, const auto& y) {
        return x.size() < y.size();
    });
    vector<int> owner(points.size(), -1), visited(points.size(), -1);
    auto augment = [&](auto&& self, int i, int mark) -> bool {
        for (int j : neighbors[i]) {
            if (visited[j] == mark) continue;
            visited[j] = mark;
            if (owner[j] < 0 || self(self,owner[j],mark)) {
                owner[j] = i;
                return true;
            }
        }
        return false;
    };
    int count = 0;
    for (int i = 0; i < ap_total && count < needed; ++i)
        count += augment(augment,i,i);
    vector<bool> assigned(ap_total);
    int verified = 0;
    for (int j = 0; j < static_cast<int>(owner.size()); ++j) {
        int i = owner[j];
        if (i < 0) continue;
        assert(!assigned[i]);
        assert(std::binary_search(neighbors[i].begin(),neighbors[i].end(),j));
        assigned[i] = true;
        ++verified;
    }
    assert(verified == count);
    return verified;
}

int main() {
    constexpr int ceiling = 499;
    const auto start = std::chrono::steady_clock::now();
    auto ds = divisors(ceiling);
    vector<int> inc(ceiling + 1);
    for (int m = 1; m <= ceiling; ++m) inc[m] = incomparable_count(ds[m]);
    int last_old = 0, last_coarse = 0, last_union = 0, last_sharp = 0, old_rows = 0, sharp_rows = 0;
    int borderline = 0;
    long long anchor_count = 0, merged_count = 0, matching_count = 0;
    std::array<int, 4> last_open_anchor{};
    for (int n = 4; n <= ceiling; ++n) {
        const int target = n*(n-1)/2+1;
        const int aps = ap_cap(n);
        vector<int> coarse(n);
        for (int m = 1; m < n; ++m) {
            coarse[m] = n-2+inc[m];
            for (int d : ds[m])
                coarse[m] += (n-1)/d - 1;
        }
        int largest_coarse = 0;
        for (int x = 1; x < n; ++x)
            for (int y = 1; x+y < n; ++y)
                largest_coarse = std::max(largest_coarse, coarse[x]+coarse[y]+coarse[x+y]);
        if (aps+3+largest_coarse <= target) continue;
        last_coarse = n;

        vector<vector<int>> pc(n+1, vector<int>(n+1)), old = pc;
        vector<vector<vector<int>>> witness(n+1, vector<vector<int>>(n+1));
        for (int a = 1; a <= n; ++a) {
            for (int b = a+1; b <= n; ++b) {
                int m = b-a;
                pc[a][b] = progression_count(n,a,b,ds[m],true);
                old[a][b] = n-2+inc[m];
                for (int d : ds[m]) old[a][b] += (a-1)/d + (n-a)/d - 1;
                witness[a][b] = witnesses(n,a,b,ds[m]);
                assert(static_cast<int>(witness[a][b].size()) <= old[a][b]);
            }
        }

        bool old_open = false, sharp_open = false;
        int row_max = 0;
        for (int a = 1; a <= n; ++a)
            for (int b = a+1; b <= n; ++b)
                for (int c = b+1; c <= n; ++c) {
                    ++anchor_count;
                    int common = progression_count(n,a,c,ds[std::gcd(b-a,c-b)],false);
                    int ap_total = pc[a][b]+pc[a][c]+pc[b][c]-2*common;
                    int ap_upper = std::min(aps,ap_total);
                    int old_bound = ap_upper+3+old[a][b]+old[a][c]+old[b][c];
                    old_open = old_open || old_bound > target;
                    const auto &ab = witness[a][b], &ac = witness[a][c], &bc = witness[b][c];
                    int sharp = ap_upper+3+static_cast<int>(ab.size()+ac.size()+bc.size());
                    if (sharp > target) {
                        ++merged_count;
                        auto all = witness_union(ab,ac,bc);
                        sharp = ap_upper+3+static_cast<int>(all.size());
                        if (sharp > target) {
                            last_union = n;
                            ++matching_count;
                            int direct = ap_total+3+static_cast<int>(all.size());
                            int conflicts = matched_conflicts(n,a,b,c,ap_total,all,direct-target);
                            sharp = std::min(sharp,direct-conflicts);
                        }
                    }
                    if (sharp > target && (!sharp_open || sharp > row_max))
                        last_open_anchor = {n,a,b,c};
                    sharp_open = sharp_open || sharp > target;
                    row_max = std::max(row_max,sharp);
                }
        if (old_open) { last_old = n; ++old_rows; }
        if (sharp_open) { last_sharp = n; ++sharp_rows; borderline = row_max; }
    }
    std::cout << "baseline last unresolved with anchor positions: " << last_old << " (" << old_rows << " rows)\n"
              << "baseline last unresolved without anchor positions: " << last_coarse << '\n'
              << "witness-union last unresolved: " << last_union << '\n'
              << "matching last unresolved: " << last_sharp << " (" << sharp_rows << " rows)\n"
              << "last unresolved anchor: " << last_open_anchor[1] << ',' << last_open_anchor[2]
              << ',' << last_open_anchor[3] << " at n=" << last_open_anchor[0]
              << ", upper bound " << borderline << '\n'
              << "anchor triples checked: " << anchor_count << ", full witness unions: " << merged_count
              << ", conflict matchings: " << matching_count << '\n'
              << "wall seconds: " << std::chrono::duration<double>(std::chrono::steady_clock::now()-start).count() << '\n';
}
