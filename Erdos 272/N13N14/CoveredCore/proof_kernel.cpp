#include <algorithm>
#include <array>
#include <bitset>
#include <cassert>
#include <cstdint>
#include <iostream>
#include <string>
#include <vector>

uint32_t read_int() {
    uint32_t value = 0;
    for (unsigned shift = 0; shift < 32; shift += 8) {
        int byte = std::cin.get();
        assert(byte != EOF);
        value |= uint32_t(byte) << shift;
    }
    return value;
}

template<size_t Width> class Replay {
    using Mask = std::bitset<Width>;
    struct Root {
        Mask candidates;
        std::vector<unsigned> unmet;
        std::array<int,2> quotas;
        unsigned length;
    };
    std::vector<Mask> neighbors, obligations;
    std::vector<unsigned> repeat_group;
    std::array<Mask,2> avoiders;
    uint64_t consumed = 0, nodes = 0;

    Mask read_mask() {
        Mask result;
        for (size_t base = 0; base < Width; base += 32) {
            uint32_t word = read_int();
            while (word) {
                result.set(base+__builtin_ctz(word));
                word &= word-1;
            }
        }
        return result;
    }

    unsigned read_byte() {
        int value = std::cin.get();
        assert(value != EOF);
        ++consumed;
        return unsigned(value);
    }

    void node(Mask candidates, int need, const std::vector<unsigned>& unmet, std::array<int,2> quotas) {
        ++nodes;
        assert(need >= 0);
        unsigned tag = read_byte();
        if (tag == 'L') {
            assert(need == 0 && !unmet.empty());
            return;
        }
        if (tag == 'S') {
            assert(candidates.count() < size_t(need));
            return;
        }
        unsigned arg = 0;
        if (tag == 'E' || tag == 'N' || tag == 'W' || tag == 'Q' || tag == 'D') {
            arg = read_byte();
            arg += 256*read_byte();
        }
        if (tag == 'E') {
            assert(arg < 2 && quotas[arg] > std::min(need,int((candidates & avoiders[arg]).count())));
            return;
        }
        std::vector<unsigned> remaining;
        remaining.reserve(unmet.size());
        auto include = [&](size_t v) {
            remaining.clear();
            std::vector<bool> used(repeat_group.size(),false);
            for (unsigned t : unmet) {
                if (!obligations[t][v]) remaining.push_back(t);
                else if (repeat_group[t] != UINT32_MAX && used[repeat_group[t]]) remaining.push_back(t);
                else if (repeat_group[t] != UINT32_MAX) used[repeat_group[t]] = true;
            }
            std::array<int,2> next{quotas[0]-avoiders[0][v],quotas[1]-avoiders[1][v]};
            node(candidates & neighbors[v],need-1,remaining,next);
            candidates.reset(v);
        };
        if (tag == 'N' || tag == 'W') {
            assert(std::find(unmet.begin(),unmet.end(),arg) != unmet.end());
            Mask allowed = candidates & obligations[arg];
            if (tag == 'N') {
                assert(allowed.none());
                return;
            }
            assert(need > 0 && allowed.any());
            for (size_t v = allowed._Find_first(); v != Width; v = allowed._Find_next(v)) include(v);
            return;
        }
        assert(tag == 'B' || tag == 'C' || tag == 'Q' || tag == 'D');
        int colors = 0;
        std::array<int,2> overlap{};
        std::vector<int> color_of(Width,-1);
        std::vector<std::pair<size_t,int>> order;
        Mask uncolored = candidates;
        while (uncolored.any()) {
            ++colors;
            Mask available = uncolored;
            std::array<bool,2> flags{};
            for (size_t v = available._Find_first(); v != Width; v = available._Find_first()) {
                available &= ~neighbors[v];
                available.reset(v);
                uncolored.reset(v);
                color_of[v] = colors;
                if (tag == 'B') order.emplace_back(v,colors);
                if (tag == 'Q')
                    for (size_t k = 0; k < 2; ++k) flags[k] = flags[k] || avoiders[k][v];
            }
            for (size_t k = 0; k < 2; ++k) overlap[k] += flags[k];
        }
        if (tag == 'C') {
            assert(colors < need);
            return;
        }
        if (tag == 'Q') {
            assert(arg < 2 && overlap[arg] < quotas[arg]);
            return;
        }
        if (tag == 'D') {
            unsigned count = 0;
            for (unsigned t : unmet)
                if (repeat_group[t] == arg) ++count;
            assert(arg < repeat_group.size() && count > 0);
            unsigned test = 0;
            while (test < repeat_group.size() && repeat_group[test] != arg) ++test;
            assert(test < repeat_group.size());
            std::vector<bool> has_color(colors+1,false);
            for (size_t v = candidates._Find_first(); v != Width; v = candidates._Find_next(v))
                if (obligations[test][v]) has_color[color_of[v]] = true;
            unsigned upper = 0;
            for (bool value : has_color) upper += value;
            assert(upper < count);
            return;
        }
        assert(need > 0);
        for (auto it = order.rbegin(); it != order.rend() && it->second >= need; ++it) include(it->first);
    }

public:
    void run() {
        unsigned v = read_int(), t = read_int(), r = read_int(), target = read_int();
        assert(v <= Width && r > 0);
        for (unsigned i = 0; i < v; ++i) neighbors.push_back(read_mask());
        for (unsigned i = 0; i < t; ++i) obligations.push_back(read_mask());
        for (unsigned i = 0; i < t; ++i) repeat_group.push_back(read_int());
        for (auto& set : avoiders) set = read_mask();
        std::vector<Root> roots;
        for (unsigned i = 0; i < r; ++i) {
            Root root;
            root.length = read_int();
            root.candidates = read_mask();
            for (auto& q : root.quotas) q = int(read_int());
            unsigned count = read_int();
            for (unsigned j = 0; j < count; ++j) {
                unsigned index = read_int();
                assert(index < t);
                root.unmet.push_back(index);
            }
            roots.push_back(std::move(root));
        }
        for (const Root& root : roots) {
            uint64_t before = consumed;
            node(root.candidates,int(target),root.unmet,root.quotas);
            assert(consumed-before == root.length);
        }
        assert(std::cin.get() == EOF);
        std::cout << r << " roots, " << nodes << " nodes, " << consumed << " bytes.\n";
    }
};

int main(int argc, char** argv) {
    std::ios::sync_with_stdio(false);
    if (argc != 2) return 2;
    int n = std::stoi(argv[1]);
    if (n == 12) Replay<4096>().run();
    else if (n == 13) Replay<8192>().run();
    else if (n == 14) Replay<16384>().run();
    else return 2;
}
