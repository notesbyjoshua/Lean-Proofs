#include <algorithm>
#include <array>
#include <bitset>
#include <cassert>
#include <chrono>
#include <fstream>
#include <iostream>
#include <numeric>
#include <string>
#include <vector>

template<int N> class Search {
    static constexpr int size = 1 << N;
    static constexpr int short_size = N-1-(3*N+2)/10;
    static constexpr int target = N*(N-1)/2+2;
    using Mask = std::bitset<size>;

    bool path_mode;
    std::ofstream proof, roots;
    std::vector<int> vertices;
    std::array<int,size> index{}, degree{};
    std::array<bool,size> ap{};
    std::vector<Mask> edges, tests;
    std::vector<int> ap_sets;
    std::array<Mask,2> endpoint_avoiders;
    std::array<int,N+1> slack{};
    long long nodes = 0;

    static int card(int s) { return __builtin_popcount(static_cast<unsigned>(s)); }

    void tag(char kind, int arg) {
        proof.put(kind);
        proof.put(static_cast<char>(arg & 255));
        proof.put(static_cast<char>(arg >> 8));
    }

    void exclude(Mask candidates, int need, const std::vector<int>& unmet, std::array<int,2> quotas) {
        ++nodes;
        assert(need >= 0 && nodes <= 250000000);
        if (static_cast<int>(candidates.count()) < need) {
            proof.put('S');
            return;
        }
        for (int j = 0; j < 2; ++j) {
            if (quotas[j] > need || (quotas[j] > 0 && static_cast<int>((candidates & endpoint_avoiders[j]).count()) < quotas[j])) {
                tag('E',j);
                return;
            }
        }
        if (need == 0) {
            assert(!unmet.empty());
            proof.put('L');
            return;
        }
        int choice = -1, smallest = size+1;
        for (int t : unmet) {
            int count = static_cast<int>((candidates & tests[t]).count());
            if (count == 0) {
                tag('N',t);
                return;
            }
            if (count < smallest) {
                choice = t;
                smallest = count;
            }
        }
        std::vector<int> remaining;
        remaining.reserve(unmet.size());
        auto select = [&](int v) {
            remaining.clear();
            for (int t : unmet)
                if (!tests[t].test(v)) remaining.push_back(t);
            auto next_quotas = quotas;
            for (int j = 0; j < 2; ++j)
                if (endpoint_avoiders[j].test(v)) --next_quotas[j];
            exclude(candidates & edges[v],need-1,remaining,next_quotas);
            candidates.reset(v);
        };
        if (smallest == 1) {
            tag('W',choice);
            select(static_cast<int>((candidates & tests[choice])._Find_first()));
            return;
        }
        std::vector<std::pair<int,int>> order;
        order.reserve(candidates.count());
        Mask uncolored = candidates;
        std::array<int,2> avoider_colors{};
        int colors = 0;
        while (uncolored.any()) {
            ++colors;
            Mask layer = uncolored;
            std::array<bool,2> has_avoider{};
            for (size_t v = layer._Find_first(); v != size; v = layer._Find_first()) {
                layer.reset(v);
                layer &= ~edges[v];
                uncolored.reset(v);
                order.emplace_back(v,colors);
                for (int j = 0; j < 2; ++j)
                    has_avoider[j] |= endpoint_avoiders[j].test(v);
            }
            for (int j = 0; j < 2; ++j) avoider_colors[j] += has_avoider[j];
        }
        if (colors < need) {
            proof.put('C');
            return;
        }
        for (int j = 0; j < 2; ++j) {
            if (avoider_colors[j] < quotas[j]) {
                tag('Q',j);
                return;
            }
        }
        if (smallest <= (path_mode ? 48 : 100)) {
            tag('W',choice);
            Mask available = candidates & tests[choice];
            for (size_t v = available._Find_first(); v != size; v = available._Find_next(v))
                select(static_cast<int>(v));
            return;
        }
        proof.put('B');
        for (auto it = order.rbegin(); it != order.rend() && it->second >= need; ++it)
            select(it->first);
    }

public:
    Search(bool path, const std::string& prefix)
        : path_mode(path), proof(prefix+".proof",std::ios::binary), roots(prefix+".roots") {
        assert(proof && roots);
        for (int s = 1; s < size; ++s) {
            int step = 0, previous = -1;
            ap[s] = true;
            for (int x = 0; x < N; ++x) {
                if (!(s & (1 << x))) continue;
                if (previous >= 0) {
                    if (step && step != x-previous) ap[s] = false;
                    step = x-previous;
                }
                previous = x;
            }
            if (card(s) >= (path_mode ? 3 : 2)) vertices.push_back(s);
            if (ap[s] && card(s) >= 3) ap_sets.push_back(s);
        }
        for (int a : vertices)
            for (int b : vertices) degree[a] += a != b && ap[a & b];
        std::stable_sort(vertices.begin(),vertices.end(),[&](int a, int b) { return degree[a] > degree[b]; });
        edges.resize(vertices.size());
        for (size_t i = 0; i < vertices.size(); ++i) {
            int a = vertices[i];
            index[a] = static_cast<int>(i);
            for (size_t j = 0; j < i; ++j)
                if (ap[a & vertices[j]] && (!path_mode || card(a & vertices[j]) <= 6)) {
                    edges[i].set(j);
                    edges[j].set(i);
                }
            if (!(a & 1)) endpoint_avoiders[0].set(i);
            if (!(a & (1 << (N-1)))) endpoint_avoiders[1].set(i);
        }
        for (int k = 0; k < N; ++k) {
            for (int a = 1; a <= k; ++a)
                for (int b = a+1; b <= k; ++b) slack[k] += b/std::gcd(a,b) > 2;
            for (int d = 1; d <= k; ++d) slack[k] -= std::max(0,k/d-2);
        }
        for (int x = 0; x < N; ++x) {
            Mask test;
            for (size_t i = 0; i < vertices.size(); ++i)
                if (!(vertices[i] & (1 << x)) && card(vertices[i]) <= short_size) test.set(i);
            tests.push_back(test);
        }
        for (int x = 0; x < N; ++x)
            for (int y = x+1; y < N; ++y) {
                int pair = (1 << x) | (1 << y);
                Mask test;
                for (size_t i = 0; i < vertices.size(); ++i)
                    if (!(vertices[i] & pair)) test.set(i);
                tests.push_back(test);
            }
        for (int t : ap_sets) {
            Mask test;
            test.set(index[t]);
            for (size_t i = 0; i < vertices.size(); ++i)
                if (!(vertices[i] & t)) test.set(i);
            tests.push_back(test);
        }
    }

    static int reflect(int mask) {
        int reflected = 0;
        for (int k = 0; k < N; ++k)
            if (mask & (1 << k)) reflected |= 1 << (N-1-k);
        return reflected;
    }

    void run() {
        int root_count = 0;
        int first_ap = static_cast<int>(tests.size()-ap_sets.size());
        std::vector<int> six;
        for (int t : ap_sets)
            if (card(t) == 6) six.push_back(t);
        int base_tests = static_cast<int>(tests.size());
        for (size_t v = 0; v < vertices.size(); ++v) {
            int a = vertices[v];
            std::vector<Mask> traces(six.size());
            for (size_t w = edges[v]._Find_first(); w != size; w = edges[v]._Find_next(w)) {
                int t = a & vertices[w];
                if (card(t) != 6) continue;
                auto it = std::lower_bound(six.begin(),six.end(),t);
                assert(it != six.end() && *it == t);
                traces[it-six.begin()].set(w);
            }
            std::vector<int> base_unmet;
            for (int t = 0; t < base_tests; ++t) {
                if (tests[t].test(v)) continue;
                if (t >= first_ap && (a & ap_sets[t-first_ap]) != ap_sets[t-first_ap]) continue;
                base_unmet.push_back(t);
            }
            for (size_t i = 0; i < six.size(); ++i) {
                if (traces[i].none()) continue;
                for (size_t j = i+1; j < six.size(); ++j) {
                    if (traces[j].none()) continue;
                    int ri = reflect(six[i]), rj = reflect(six[j]);
                    if (std::array{a,six[i],six[j]} > std::array{reflect(a),std::min(ri,rj),std::max(ri,rj)}) continue;
                    Mask left, right;
                    for (size_t x = traces[i]._Find_first(); x != size; x = traces[i]._Find_next(x)) {
                        Mask mates = edges[x] & traces[j];
                        for (size_t y = mates._Find_first(); y != size; y = mates._Find_next(y))
                            if (card(vertices[x] & vertices[y]) < 6) {
                                left.set(x);
                                right.set(y);
                            }
                    }
                    if (left.none()) continue;
                    tests.push_back(left);
                    tests.push_back(right);
                    std::vector<int> unmet = base_unmet;
                    unmet.push_back(base_tests);
                    unmet.push_back(base_tests+1);
                    std::array<int,2> quotas{};
                    for (int k = 0; k < 2; ++k) {
                        int endpoint = 1 << (k ? N-1 : 0);
                        int correction = 0;
                        for (int t : {a,six[i],six[j]})
                            if (ap[t] && (t & endpoint)) correction = std::max(correction,slack[card(t)-1]);
                        quotas[k] = N+1+correction-endpoint_avoiders[k].test(v);
                    }
                    auto start = proof.tellp();
                    exclude(edges[v],target-1,unmet,quotas);
                    roots << a << ' ' << six[i] << ' ' << six[j] << ' ' << proof.tellp()-start << '\n';
                    tests.resize(base_tests);
                    ++root_count;
                    if (root_count % 25 == 0) std::cerr << root_count << " roots, " << nodes << " nodes\n";
                }
            }
        }
        assert(proof && roots);
        std::cout << root_count << " roots, " << nodes << " nodes, " << proof.tellp() << " bytes\n";
    }
    void run_star(bool present) {
        int root_count = 0;
        for (int x = 0; x < N; ++x) {
            for (int y = 0; y < N; ++y) {
                if (x == y || std::pair{x,y} > std::pair{N-1-x,N-1-y}) continue;
                const int edge = (1 << x) | (1 << y);
                const int v = index[edge];
                Mask candidates;
                for (size_t w = 0; w < vertices.size(); ++w) {
                    const int s = vertices[w];
                    if (present && !edges[v].test(w)) continue;
                    if (!present && card(s & edge) != 1) continue;
                    if (card(s) == 2 && !(s & (1 << x))) continue;
                    candidates.set(w);
                }
                std::vector<int> unmet;
                for (int t = 0; t < N; ++t)
                    if (!present || !tests[t].test(v)) unmet.push_back(t);
                int test = N;
                for (int a = 0; a < N; ++a)
                    for (int b = a+1; b < N; ++b, ++test)
                        if (a != x && b != x && (!present || !tests[test].test(v))) unmet.push_back(test);
                Mask long_candidates;
                for (size_t w = candidates._Find_first(); w != size; w = candidates._Find_next(w)) {
                    const int s = vertices[w];
                    if (card(s) < 6) continue;
                    for (int t : ap_sets)
                        if (card(t) == 6 && (s & t) == t) {
                            long_candidates.set(w);
                            break;
                        }
                }
                unmet.push_back(static_cast<int>(tests.size()));
                tests.push_back(long_candidates);
                std::array<int,2> quotas={N+1-(x == 0 ? short_size : 1),N+1-(x == N-1 ? short_size : 1)};
                if (present) {
                    quotas[0]-=endpoint_avoiders[0].test(v);
                    quotas[1]-=endpoint_avoiders[1].test(v);
                }
                auto start = proof.tellp();
                exclude(candidates,target-(present ? 1 : 0),unmet,quotas);
                tests.pop_back();
                roots << x << ' ' << y << ' ' << proof.tellp()-start << '\n';
                roots.flush();
                ++root_count;
                if (root_count % 12 == 0) std::cerr << root_count << " roots, " << nodes << " nodes\n";
            }
        }
        assert(proof && roots);
        std::cout << root_count << " roots, " << nodes << " nodes, " << proof.tellp() << " bytes\n";
    }

};

int main(int argc, char** argv) {
    if (argc != 2 && argc != 4) return 2;
    auto start = std::chrono::steady_clock::now();
    if (argc == 2) {
        Search<12>(true,argv[1]).run();
    } else {
        const int n = std::stoi(argv[1]);
        const std::string mode = argv[2];
        if (mode != "present" && mode != "missing") return 2;
        bool present = mode == "present";
        if (n == 12) Search<12>(false,argv[3]).run_star(present);
        else if (n == 13) Search<13>(false,argv[3]).run_star(present);
        else if (n == 14) Search<14>(false,argv[3]).run_star(present);
        else return 2;
    }
    std::cout << "Wall seconds: " << std::chrono::duration<double>(std::chrono::steady_clock::now()-start).count() << '\n';
}
