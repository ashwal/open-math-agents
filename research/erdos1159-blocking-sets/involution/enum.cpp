// Exhaustive affine-shell search in PG(2,13). Input lines give decimal masks
// axis, center, cap, singly occupied rays, and doubly occupied rays.
#include <algorithm>
#include <array>
#include <cstdint>
#include <iostream>
#include <stdexcept>
#include <string>

using Bits = unsigned __int128;
constexpr int q = 13;
constexpr int rays = q + 1;
constexpr int shells = (q - 1) / 2;
constexpr Bits allLines = (Bits(1) << (rays * shells)) - 1;

int pop(int mask) { return __builtin_popcount(static_cast<unsigned>(mask)); }
int first(int mask) { return __builtin_ctz(static_cast<unsigned>(mask)); }
int bit(int n) { return 1 << n; }
int shell(int k) {
    k = (k % q + q) % q;
    return std::min(k, q - k);
}
int popLines(Bits lines) {
    return __builtin_popcountll(static_cast<uint64_t>(lines))
        + __builtin_popcountll(static_cast<uint64_t>(lines >> 64));
}

struct Loads {
    Bits ones = 0, twos = 0, fours = 0;
    Loads add(Bits support) const {
        return {ones ^ support, twos ^ (ones & support), fours ^ (twos & ones & support)};
    }
};

struct Search {
    std::array<std::array<Bits, 64>, rays> support{};
    std::array<int, rays> count{}, solution{};
    int cap = 0;
    uint64_t nodes = 0;

    Search() {
        for (int i = 0; i < rays; ++i) {
            for (int j = 0; j < rays; ++j) {
                if (i == j) continue;
                int u = i == q ? 0 : 1, v = i == q ? 1 : i;
                int x = j == q ? 0 : 1, y = j == q ? 1 : j;
                for (int k = 1; k <= shells; ++k) {
                    int row = shells * i + shell((u*y-v*x)*k) - 1;
                    support[j][bit(k-1)] |= Bits(1) << row;
                }
            }
        }
        // Different shells on the same ray touch disjoint noncentral line pairs.
        for (int j = 0; j < rays; ++j) {
            Bits occupied = 0;
            for (int k = 0; k < shells; ++k) {
                Bits col = support[j][bit(k)];
                if (popLines(col) != q || (occupied & col)) throw std::logic_error("column");
                occupied |= col;
            }
            for (int mask = 1; mask < 64; ++mask) {
                support[j][mask] |= support[j][mask & (mask-1)] | support[j][mask & -mask];
            }
        }
    }

    bool scalarMinimum(int mask) const {
        for (int a = 2; a <= shells; ++a) {
            int image = 0;
            for (int k = 0; k < shells; ++k) {
                if (mask & bit(k)) image |= bit(shell(a*(k+1))-1);
            }
            if (image < mask) return false;
        }
        return true;
    }

    bool visit(Loads loads, int remaining, int anchor) {
        ++nodes;
        Bits empty = allLines & ~(loads.ones | loads.twos | loads.fours);
        if (!remaining) return empty == 0;
        Bits full = cap == 4 ? loads.fours : loads.fours & loads.ones;
        std::array<int, rays> allowed{}, mandatory{};
        Bits reachable = 0, several = 0;
        for (int todo = remaining; todo; todo &= todo-1) {
            int j = first(todo);
            for (int k = 0; k < shells; ++k) {
                if (!(support[j][bit(k)] & full)) allowed[j] |= bit(k);
            }
            if (pop(allowed[j]) < count[j]) return false;
            Bits possible = support[j][allowed[j]];
            several |= reachable & possible;
            reachable |= possible;
        }
        if (empty & ~reachable) return false;
        Bits unique = empty & ~several;
        int pick = -1, lowest = 1000000;
        for (int todo = remaining; todo; todo &= todo-1) {
            int j = first(todo);
            if (unique) {
                for (int k = 0; k < shells; ++k) {
                    if ((allowed[j] & bit(k)) && (support[j][bit(k)] & unique)) mandatory[j] |= bit(k);
                }
            }
            int required = count[j] - pop(mandatory[j]);
            if (required < 0) return false;
            int n = pop(allowed[j]) - pop(mandatory[j]);
            int choices = required == 0 ? 1 : required == 1 ? n : n*(n-1)/2;
            int rank = j == anchor ? 0 : 1000*choices - popLines(support[j][allowed[j]] & empty);
            if (rank < lowest) { lowest = rank; pick = j; }
        }
        int free = allowed[pick] & ~mandatory[pick];
        for (int sub = free;; sub = (sub-1) & free) {
            int selected = sub | mandatory[pick];
            if (pop(selected) == count[pick] && (pick != anchor || scalarMinimum(selected))) {
                solution[pick] = selected;
                if (visit(loads.add(support[pick][selected]), remaining ^ bit(pick), -1)) return true;
            }
            if (!sub) break;
        }
        return false;
    }

    bool run(int axis, int center, int bound, int singles, int doubles) {
        if ((bound != 4 && bound != 5) || (center != 0 && center != 1)
            || (singles & doubles) || (axis|singles|doubles) >= bit(rays)
            || pop(axis) < 1 || pop(axis) > bound) throw std::logic_error("bad profile");
        cap = bound; nodes = 0; solution.fill(0);
        Loads initial;
        for (int j = 0; j < rays; ++j) {
            int a = bool(axis & bit(j));
            count[j] = (doubles & bit(j)) ? 2 : bool(singles & bit(j));
            int radial = a + center + 2*count[j];
            if (radial < 1 || radial > cap) throw std::logic_error("radial load");
            if (a) initial.ones |= Bits(63) << (shells*j);
        }
        int occupied = singles | doubles;
        int anchor = occupied ? first(doubles ? doubles : singles) : -1;
        return visit(initial, occupied, anchor);
    }
};

int main(int argc, char** argv) {
    Search search;
    if (argc == 2 && std::string(argv[1]) == "--geometry") {
        for (int j=0; j<rays; ++j) for (int k=0; k<shells; ++k) {
            Bits m = search.support[j][bit(k)];
            std::cout << j << ' ' << k+1 << ' ' << uint64_t(m >> 64)
                << ' ' << uint64_t(m) << '\n';
        }
        return 0;
    }
    if (argc != 1) return 2;
    int axis, center, cap, singles, doubles;
    while (std::cin >> axis >> center >> cap >> singles >> doubles) {
        bool found = search.run(axis, center, cap, singles, doubles);
        std::cout << (found ? "SAT" : "UNSAT") << ' ' << search.nodes;
        if (found) for (auto mask : search.solution) std::cout << ' ' << mask;
        std::cout << '\n';
    }
    return !std::cin.eof();
}
