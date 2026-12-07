#include <algorithm>
#include <array>
#include <cassert>
#include <chrono>
#include <iostream>
#include <numeric>
#include <vector>

using std::array;
using std::vector;

struct AP {
    int first, last, step;
    bool contains(int x) const {
        return first <= x && x <= last && (x-first)%step == 0;
    }
};

struct Triangle {
    int x, y, z;
    bool contains(int a) const {
        return x == a || y == a || z == a;
    }
};

int progression_cap(int n) {
    int bound = 0;
    for (int d = 1; 2*d < n; ++d) {
        int s = (n-1)/d+2;
        bound += s*s/4-3;
    }
    return bound;
}

int count_through(int n, int a, int b, const vector<int>& ds) {
    int count = 0;
    for (int d : ds) count += ((a-1)/d+1)*((n-b)/d+1);
    return count;
}

vector<int> pair_witnesses(int n, int a, int b, const vector<int>& ds) {
    int m = b-a, base = n+1;
    vector<int> out;
    auto add = [&](int x, int y, int z) {
        array<int,3> t{x,y,z};
        std::sort(t.begin(),t.end());
        if (t[0] < t[1] && t[1] < t[2] && t[1]-t[0] != t[2]-t[1])
            out.push_back((t[0]*base+t[1])*base+t[2]);
    };
    for (int z = 1; z <= n; ++z) add(a,b,z);
    for (int d : ds) {
        if (d == m) break;
        for (int x = a-d; x >= 1; x -= d)
            if (std::gcd(a-x,m) > d) add(a,a+d,x);
        for (int x = b+d; x <= n; x += d)
            if (std::gcd(x-a,m) > d) add(a,a+d,x);
        for (int e : ds)
            if (d < e && e%d) add(a,a+d,a+e);
    }
    std::sort(out.begin(),out.end());
    out.erase(std::unique(out.begin(),out.end()),out.end());
    return out;
}

vector<AP> pair_progressions(int n, int a, int b, const vector<int>& ds) {
    vector<AP> out;
    for (int d : ds)
        for (int first = a; first >= 1; first -= d)
            for (int last = b; last <= n; last += d)
                if (last-first >= 2*d) out.push_back({first,last,d});
    return out;
}

int conflict_matching(const vector<AP>& aps, const vector<Triangle>& pool,
                      const vector<int>& eligible, int needed, int first_anchor, int second_anchor) {
    if (needed <= 0) return 0;
    vector<vector<int>> neighbors;
    for (const auto& ap : aps) {
        neighbors.emplace_back();
        for (int j : eligible) {
            auto [x,y,z] = pool[j];
            if (ap.contains(x) && ap.contains(y) && ap.contains(z)) neighbors.back().push_back(j);
        }
    }
    vector<int> order(aps.size()), owner(pool.size(),-1), visited(pool.size(),-1);
    std::iota(order.begin(),order.end(),0);
    std::stable_sort(order.begin(),order.end(),[&](int i, int j) {
        return neighbors[i].size() < neighbors[j].size();
    });
    auto augment = [&](auto&& self, int i, int stamp) -> bool {
        for (int j : neighbors[i]) {
            if (visited[j] == stamp) continue;
            visited[j] = stamp;
            if (owner[j] < 0 || self(self,owner[j],stamp)) {
                owner[j] = i;
                return true;
            }
        }
        return false;
    };
    int count = 0;
    for (int i : order) {
        count += augment(augment,i,i);
        if (count >= needed) break;
    }
    vector<bool> used(aps.size());
    int verified = 0;
    for (int j = 0; j < static_cast<int>(owner.size()); ++j) {
        int i = owner[j];
        if (i < 0) continue;
        assert(!used[i]);
        assert(std::binary_search(neighbors[i].begin(),neighbors[i].end(),j));
        used[i] = true;
        ++verified;
    }
    assert(verified == count);
    if (verified >= needed) return verified;

    // Unused AP slots can conflict with each other.
    for (int i = 0; i < static_cast<int>(aps.size()); ++i) {
        if (used[i]) continue;
        for (int j = 0; j < i; ++j) {
            if (used[j]) continue;
            if (aps[i].contains(first_anchor) == aps[j].contains(first_anchor) ||
                aps[i].contains(second_anchor) == aps[j].contains(second_anchor)) continue;
            const auto& a = aps[i];
            const auto& b = aps[j];
            bool meets = false;
            for (int x = a.first; x <= a.last; x += a.step)
                if (b.contains(x)) { meets = true; break; }
            if (meets) continue;
            used[i] = used[j] = true;
            if (++verified >= needed) return verified;
            break;
        }
    }
    return verified;
}

int main() {
    constexpr int ceiling = 649;
    const auto start = std::chrono::steady_clock::now();
    vector<vector<int>> ds(ceiling+1), prefix(ceiling+1,vector<int>{0});
    vector<int> incomparable(ceiling+1);
    for (int d = 1; d <= ceiling; ++d)
        for (int m = d; m <= ceiling; m += d) ds[m].push_back(d);
    for (int m = 1; m <= ceiling; ++m) {
        for (int d : ds[m])
            for (int e : ds[m])
                incomparable[m] += d < e && e%d != 0;
        for (int i = 1; i <= ceiling-m-1; ++i)
            prefix[m].push_back(prefix[m].back()+static_cast<int>(ds[std::gcd(i,m)].size())-1);
    }
    int last_coarse = 0, last_catalogue = 0, last_matching = 0, last_open = 0, printed = 0;
    long long partitions = 0, catalogues = 0, matchings = 0, open = 0;
    for (int n = 6; n <= ceiling; ++n) {
        const int base = n+1, target = n*(n-1)/2+1, cap = progression_cap(n);
        int maximum = 0;
        for (int m = 1; m < n; ++m) {
            int len = n-1-m;
            for (int left = 0; 2*left <= len; ++left)
                maximum = std::max(maximum,n-2+incomparable[m]+prefix[m][left]+prefix[m][len-left]);
        }
        if (cap+1+4*maximum <= target) continue;
        last_coarse = n;

        vector<vector<vector<int>>> wit(base,vector<vector<int>>(base));
        vector<vector<vector<AP>>> aps(base,vector<vector<AP>>(base));
        for (int a = 1; a <= n; ++a)
            for (int b = a+1; b <= n; ++b) {
                wit[a][b] = pair_witnesses(n,a,b,ds[b-a]);
                aps[a][b] = pair_progressions(n,a,b,ds[b-a]);
            }
        vector<int> triple(base*base*base);
        auto tri_count = [&](int a, int b, int c) -> int& {
            return triple[(a*base+b)*base+c];
        };
        for (int a = 1; a <= n; ++a)
            for (int b = a+1; b <= n; ++b)
                for (int c = b+1; c <= n; ++c)
                    tri_count(a,b,c) = count_through(n,a,c,ds[std::gcd(b-a,c-b)]);

        long long row_open = 0;
        for (int a = 1; a <= n; ++a)
            for (int b = a+1; b <= n; ++b)
                for (int c = b+1; c <= n; ++c)
                    for (int d = c+1; d <= n; ++d) {
                        const array<int,4> w{a,b,c,d};
                        const int correction = -2*(tri_count(a,b,c)+tri_count(a,b,d)+
                            tri_count(a,c,d)+tri_count(b,c,d))+
                            4*count_through(n,a,d,ds[std::gcd(std::gcd(b-a,c-b),d-c)]);
                        for (int mate = 1; mate <= 3; ++mate) {
                            ++partitions;
                            int p = 1, q = 2;
                            if (p == mate) p = 3;
                            if (q == mate) q = 3;
                            const array<int,2> left{a,w[mate]}, right{w[p],w[q]};
                            int raw = 0, ap_total = correction;
                            for (int x : left)
                                for (int y : right) {
                                    int l = std::min(x,y), r = std::max(x,y);
                                    raw += static_cast<int>(wit[l][r].size());
                                    ap_total += static_cast<int>(aps[l][r].size());
                                }
                            if (std::min(cap,ap_total)+1+raw <= target) continue;
                            ++catalogues;
                            last_catalogue = n;
                            vector<std::pair<int,int>> witness_slots;
                            array<vector<AP>,4> progression_slots;
                            for (int i = 0; i < 2; ++i)
                                for (int j = 0; j < 2; ++j) {
                                    int x = left[i], y = right[j];
                                    int l = std::min(x,y), r = std::max(x,y);
                                    int u = left[1-i], v = right[1-j], pattern = 2*i+j;
                                    for (int code : wit[l][r]) {
                                        Triangle t{code/(base*base),code/base%base,code%base};
                                        if (!t.contains(u) && !t.contains(v)) witness_slots.emplace_back(code,pattern);
                                    }
                                    for (const auto& ap : aps[l][r])
                                        if (!ap.contains(u) && !ap.contains(v)) progression_slots[pattern].push_back(ap);
                                }
                            assert(ap_total == static_cast<int>(progression_slots[0].size()+progression_slots[1].size()+
                                progression_slots[2].size()+progression_slots[3].size()));
                            std::sort(witness_slots.begin(),witness_slots.end());
                            vector<Triangle> pool;
                            vector<int> support;
                            int previous = -1;
                            for (auto [code,pattern] : witness_slots) {
                                if (code != previous) {
                                    pool.push_back({code/(base*base),code/base%base,code%base});
                                    support.push_back(0);
                                    previous = code;
                                }
                                support.back() |= 1 << pattern;
                            }
                            if (std::min(cap,ap_total)+1+static_cast<int>(pool.size()) <= target) continue;

                            int bound = 0;
                            for (int patterns : {6,9,7,11,13,14,15}) {
                                vector<AP> permitted;
                                for (int i = 0; i < 4; ++i)
                                    if (patterns & (1 << i))
                                        permitted.insert(permitted.end(),progression_slots[i].begin(),progression_slots[i].end());
                                vector<int> eligible;
                                for (int i = 0; i < static_cast<int>(support.size()); ++i)
                                    if (support[i] & patterns) eligible.push_back(i);
                                int pairs = __builtin_popcount(static_cast<unsigned>(patterns)) == 3;
                                int direct = pairs+static_cast<int>(permitted.size()+eligible.size());
                                int upper = pairs+std::min(cap,static_cast<int>(permitted.size()))+static_cast<int>(eligible.size());
                                if (upper > target) {
                                    ++matchings;
                                    last_matching = n;
                                    upper = std::min(upper,direct-conflict_matching(permitted,pool,eligible,direct-target,a,w[p]));
                                }
                                bound = std::max(bound,upper);
                            }
                            if (bound > target) {
                                ++row_open;
                                last_open = n;
                                if (printed < 25) {
                                    ++printed;
                                    std::cout << "open " << n << " " << a << ',' << w[mate] << " | "
                                              << w[p] << ',' << w[q] << " bound " << bound << '\n';
                                }
                            }
                        }
                    }
        if (row_open) std::cout << "row " << n << " unresolved partitions " << row_open << '\n';
        open += row_open;
    }
    std::cout << "last coarse row " << last_coarse << ", last filtered catalogue row " << last_catalogue
              << ", last matching row " << last_matching << ", last unresolved row " << last_open << '\n'
              << "partitions " << partitions << ", filtered catalogues " << catalogues
              << ", matchings " << matchings << ", open " << open << '\n'
              << "wall seconds " << std::chrono::duration<double>(std::chrono::steady_clock::now()-start).count() << '\n';
}
