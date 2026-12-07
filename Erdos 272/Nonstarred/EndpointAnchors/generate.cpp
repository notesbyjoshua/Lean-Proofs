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

    int minimum_intersection;
    bool reaches_endpoint;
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
        if (smallest <= 12) {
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
    Search(int minimum, bool at_endpoint, const std::string& prefix)
        : minimum_intersection(minimum), reaches_endpoint(at_endpoint),
          proof(prefix+".proof",std::ios::binary), roots(prefix+".roots") {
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
            if (card(s) >= 3) vertices.push_back(s);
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
                if (ap[a & vertices[j]]) {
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

    void run() {
        int root_count = 0;
        int first_ap = static_cast<int>(tests.size()-ap_sets.size());
        for (size_t i = 0; i < vertices.size(); ++i)
            for (size_t j = i+1; j < vertices.size(); ++j) {
                int a = vertices[i], b = vertices[j], common = a & b;
                if (!ap[common] || card(common) < minimum_intersection) continue;
                if (reaches_endpoint && !(common & (1 | (1 << (N-1))))) continue;
                std::vector<int> unmet;
                for (int t = 0; t < static_cast<int>(tests.size()); ++t) {
                    if (tests[t].test(i) || tests[t].test(j)) continue;
                    if (t >= first_ap) {
                        int sub = ap_sets[t-first_ap];
                        if ((a & sub) != sub && (b & sub) != sub) continue;
                    }
                    unmet.push_back(t);
                }
                std::array<int,2> quotas{};
                for (int k = 0; k < 2; ++k) {
                    quotas[k] = N+1-endpoint_avoiders[k].test(i)-endpoint_avoiders[k].test(j);
                    int endpoint = 1 << (k ? N-1 : 0);
                    for (int t : {common, a, b})
                        if (ap[t] && (t & endpoint))
                            quotas[k] = std::max(quotas[k],N+1+slack[card(t)-1]
                                -endpoint_avoiders[k].test(i)-endpoint_avoiders[k].test(j));
                }
                auto start = proof.tellp();
                exclude(edges[i] & edges[j],target-2,unmet,quotas);
                roots << a << ' ' << b << ' ' << proof.tellp()-start << '\n';
                ++root_count;
            }
        assert(proof && roots);
        std::cout << N << ' ' << minimum_intersection << ' ' << root_count << ' ' << nodes << ' ' << proof.tellp() << '\n';
    }
};

int main(int argc, char** argv) {
    if (argc != 4 && argc != 5) return 2;
    if (argc == 5 && std::string(argv[4]) != "--endpoint") return 2;
    int n = std::stoi(argv[1]);
    int minimum = std::stoi(argv[2]);
    if (minimum < 6 || minimum >= n) return 2;
    auto start = std::chrono::steady_clock::now();
    bool at_endpoint = argc == 5;
    if (n == 12) Search<12>(minimum,at_endpoint,argv[3]).run();
    else if (n == 13) Search<13>(minimum,at_endpoint,argv[3]).run();
    else if (n == 14) Search<14>(minimum,at_endpoint,argv[3]).run();
    else return 2;
    std::cout << "Wall seconds: " << std::chrono::duration<double>(std::chrono::steady_clock::now()-start).count() << '\n';
}
