// Test every way to retain at least seventeen of the specified 24 points.
// All outside points are initially available for addition. Input is 24 triples.
#include <algorithm>
#include <array>
#include <bit>
#include <cstdint>
#include <iostream>
#include <stdexcept>
#include <vector>

constexpr int order = 13;
constexpr int count = 183;
using Point = std::array<int, 3>;
using Mask = std::array<std::uint64_t, 3>;

struct Search {
    std::vector<Point> points;
    std::array<Mask, count> lines{};
    std::array<std::vector<int>, count> pencil;
    std::array<int, count> load{};
    std::vector<int> initial;
    Mask outside{};
    std::uint64_t roots = 0, nodes = 0;

    Search() {
        for (int y = 0; y < order; ++y)
            for (int z = 0; z < order; ++z) points.push_back({1, y, z});
        for (int z = 0; z < order; ++z) points.push_back({0, 1, z});
        points.push_back({0, 0, 1});

        Point input;
        std::array<bool, count> member{};
        while (std::cin >> input[0] >> input[1] >> input[2]) {
            auto at = std::find(points.begin(), points.end(), input);
            if (at == points.end()) throw std::runtime_error("invalid coordinate");
            int id = static_cast<int>(at - points.begin());
            if (member[id]) throw std::runtime_error("repeated point");
            initial.push_back(id);
            member[id] = true;
        }
        if (!std::cin.eof() || initial.size() != 24) throw std::runtime_error("expected 24 points");

        for (int i = 0; i < count; ++i) {
            auto [x, y, z] = points[i];
            const auto bit = std::uint64_t{1} << (i % 64);
            if (!member[i]) outside[i / 64] |= bit;
            for (int l = 0; l < count; ++l) {
                auto [a, b, c] = points[l];
                if ((a * x + b * y + c * z) % order) continue;
                pencil[i].push_back(l);
                lines[l][i / 64] |= bit;
                load[l] += member[i];
            }
            if (pencil[i].size() != 14) throw std::runtime_error("bad incidence");
        }
        std::array<int, 6> histogram{};
        for (int n : load) {
            if (n < 1 || n > 5) throw std::runtime_error("unexpected initial set");
            ++histogram[n];
        }
        if (histogram != std::array<int, 6>{0, 117, 9, 33, 18, 6})
            throw std::runtime_error("unexpected initial spectrum");
    }

    void remove_line(Mask& eligible, int l) const {
        for (int word = 0; word < 3; ++word) eligible[word] &= ~lines[l][word];
    }

    bool extend(Mask eligible) {
        ++nodes;
        Mask options{};
        int best = count + 1;
        for (int l = 0; l < count; ++l) {
            if (load[l]) continue;
            Mask available{};
            int n = 0;
            for (int w = 0; w < 3; ++w) {
                available[w] = eligible[w] & lines[l][w];
                n += std::popcount(available[w]);
            }
            if (!n) return false;
            if (n < best) { best = n; options = available; }
        }
        if (best == count + 1) return true;
        // A valid extension contains a first eligible point on this empty line.
        for (int w = 0; w < 3; ++w) {
            while (options[w]) {
                int j = std::countr_zero(options[w]);
                int p = 64 * w + j;
                options[w] &= options[w] - 1;
                eligible[w] &= ~(std::uint64_t{1} << j);
                Mask next = eligible;
                for (int l : pencil[p]) if (++load[l] == 4) remove_line(next, l);
                if (extend(next)) return true;
                for (int l : pencil[p]) --load[l];
            }
        }
        return false;
    }

    bool remove_initial(int left, int start) {
        if (left == 0) {
            if (*std::max_element(load.begin(), load.end()) > 4) return false;
            ++roots;
            auto eligible = outside;
            for (int l = 0; l < count; ++l) if (load[l] == 4) remove_line(eligible, l);
            return extend(eligible);
        }
        for (int i = start; i + left <= static_cast<int>(initial.size()); ++i) {
            for (int l : pencil[initial[i]]) --load[l];
            if (remove_initial(left - 1, i + 1)) return true;
            for (int l : pencil[initial[i]]) ++load[l];
        }
        return false;
    }
};

int main() {
    Search search;
    for (int omitted = 0; omitted <= 7; ++omitted) {
        search.roots = search.nodes = 0;
        if (search.remove_initial(omitted, 0)) {
            std::cerr << "A blocking four-arc exists in this neighborhood.\n";
            return 1;
        }
        std::cout << omitted << " omitted, " << search.roots << " admissible cores, "
                  << search.nodes << " extension nodes, no blocker.\n";
    }
}
