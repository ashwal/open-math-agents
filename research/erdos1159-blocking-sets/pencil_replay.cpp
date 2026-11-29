#include <algorithm>
#include <array>
#include <cassert>
#include <iostream>
#include <map>
#include <numeric>
#include <set>
#include <string>
#include <unordered_map>
#include <vector>

// Independent direct-product and meet-in-the-middle replay over the prime field.
constexpr int p = 13;
using Profile = std::array<int, p>;
using Coefficients = std::array<int, 4>;
using Vector = std::array<int, 6>;
constexpr int max_columns = 10;
using State = std::array<Coefficients, max_columns>;

int mod(int n) { return ((n % p) + p) % p; }

struct Column {
    int x, size;
    std::map<Coefficients, int> sets;
};

// Each bitmask is an actual subset of F_13. Record its monic polynomial.
Column make_column(int x, int size) {
    Column col{x, size, {}};
    for (int mask = 0; mask < (1 << p); ++mask) {
        if (__builtin_popcount(static_cast<unsigned>(mask)) != size)
            continue;
        Coefficients c{1, 0, 0, 0};
        for (int y = 0; y < p; ++y) {
            if (!(mask & (1 << y)))
                continue;
            for (int i = size; i > 0; --i)
                c[i] = mod(c[i] - y * c[i - 1]);
        }
        assert(!col.sets.count(c));
        col.sets[c] = mask;
    }
    return col;
}

struct Term {
    std::array<int, max_columns> orders{};
    Vector weight{};
};

// Expand prod (1+x*z)^(n_i-orders_i) directly. Keep terms whose
// exponents in both homogeneous variables are strictly below 13.
Vector weight(const std::vector<Column> &columns, const std::array<int, max_columns> &orders) {
    std::array<int, 25> coefficients{};
    coefficients[0] = 1;
    int degree = 0;
    for (size_t i = 0; i < columns.size(); ++i) {
        for (int j = orders[i]; j < columns[i].size; ++j) {
            ++degree;
            for (int k = degree; k >= 1; --k)
                coefficients[k] = mod(coefficients[k] + columns[i].x * coefficients[k - 1]);
        }
    }
    Vector result{};
    for (int e = degree - 12; e <= 12; ++e)
        result[e - degree + 12] = coefficients[e];
    return result;
}

struct Layer {
    std::vector<Term> earlier;
    std::array<Vector, max_columns> linear{};
};

void terms(const std::vector<Column> &cols, Layer &layer, Term &term, int i, int left,
           int level) {
    if (i == static_cast<int>(cols.size())) {
        if (left)
            return;
        term.weight = weight(cols, term.orders);
        auto iter = std::find(term.orders.begin(), term.orders.end(), level);
        if (iter == term.orders.end())
            layer.earlier.push_back(term);
        else
            layer.linear[iter - term.orders.begin()] = term.weight;
        return;
    }
    for (int j = 0; j <= std::min(left, cols[i].size); ++j) {
        term.orders[i] = j;
        terms(cols, layer, term, i + 1, left - j, level);
    }
}

using Options = std::array<std::vector<int>, max_columns>;

// Pack a field vector into an integer for exact equality in the hash table.
int key(const Vector &vec) {
    int packed = 0;
    for (int x : vec)
        packed = p * packed + mod(x);
    return packed;
}

template <class Callback>
void halves(const Options &options, const std::array<Vector, max_columns> &rows, int i, int end,
            int code, Vector sum, const Callback &callback) {
    if (i == end) {
        callback(code, sum);
        return;
    }
    for (int v : options[i]) {
        Vector next = sum;
        for (size_t j = 0; j < sum.size(); ++j)
            next[j] += v * rows[i][j];
        halves(options, rows, i + 1, end, code * p + v, next, callback);
    }
}

struct Replay {
    std::vector<Column> cols;
    std::array<Layer, 4> layers;
    std::array<long long, 4> paths{};
    std::map<int, long long> blocking_by_cap;
    // At most three elementary coefficients. Use base 13 to address prefixes.
    std::array<std::array<std::map<int, std::set<int>>, 4>, max_columns> extensions;

    int count;
    explicit Replay(Profile profile) {
        for (int x = 0; x < p; ++x)
            if (profile[x])
                cols.push_back(make_column(x, profile[x]));
        count = static_cast<int>(cols.size());
        assert(count >= 8 && count <= max_columns);
        for (int i = 0; i < count; ++i) {
            for (auto &[co, mask] : cols[i].sets) {
                int prefix = 0;
                for (int j = 1; j <= 3; ++j) {
                    extensions[i][j][prefix].insert(co[j]);
                    prefix = prefix * p + co[j];
                }
            }
        }
        for (int l = 1; l <= 3; ++l) {
            Term term{};
            terms(cols, layers[l], term, 0, l, l);
        }
    }

    void incidence(const State &c) {
        std::array<std::array<int, p>, p> lines{};
        for (int i = 0; i < count; ++i) {
            int mask = cols[i].sets.at(c[i]);
            for (int y = 0; y < p; ++y) {
                if (!(mask & (1 << y)))
                    continue;
                for (int m = 0; m < p; ++m)
                    ++lines[m][mod(y - m * cols[i].x)];
            }
        }
        int cap = 4; // The marked direction has largest load 1+3.
        for (const auto &parallel_class : lines) {
            if (!*std::min_element(parallel_class.begin(), parallel_class.end()))
                return;
            cap =
                std::max(cap, *std::max_element(parallel_class.begin(), parallel_class.end()));
        }
        ++blocking_by_cap[cap];
    }

    void extend(const State &c, int level) {
        ++paths[level - 1];
        if (level == 4) {
            incidence(c);
            return;
        }
        const auto &layer = layers[level];
        Options options;
        for (int i = 0; i < count; ++i) {
            int prefix = 0;
            for (int j = 1; j < level; ++j)
                prefix = prefix * p + c[i][j];
            const auto &values = extensions[i][level].at(prefix);
            if (level == 1 && i < 2)
                options[i] = {0};
            else
                options[i].assign(values.begin(), values.end());
        }
        Vector baseline{};
        for (const auto &term : layer.earlier) {
            int scalar = 1;
            for (int i = 0; i < count; ++i)
                if (term.orders[i])
                    scalar = mod(scalar * c[i][term.orders[i]]);
            for (size_t j = 0; j < baseline.size(); ++j)
                baseline[j] += scalar * term.weight[j];
        }
        std::unordered_multimap<int, int> left;
        halves(options, layer.linear, 0, count / 2, 0, Vector{},
               [&](int code, const Vector &sum) { left.emplace(key(sum), code); });
        halves(options, layer.linear, count / 2, count, 0, baseline,
               [&](int right, Vector rhs) {
                   for (int &x : rhs)
                       x = -x;
                   auto [it, end] = left.equal_range(key(rhs));
                   for (; it != end; ++it) {
                       State next = c;
                       int a = it->second, b = right;
                       for (int i = count / 2 - 1; i >= 0; --i) {
                           next[i][level] = a % p;
                           a /= p;
                       }
                       for (int i = count - 1; i >= count / 2; --i) {
                           next[i][level] = b % p;
                           b /= p;
                       }
                       if (level == 1) {
                           int first = 0;
                           for (const auto &row : next)
                               if (row[1]) {
                                   first = row[1];
                                   break;
                               }
                           if (first > 1)
                               continue;
                       }
                       extend(next, level + 1);
                   }
               });
    }
};

int main(int argc, char **argv) {
    if (argc != 2 || std::string(argv[1]).size() != p) {
        std::cerr << "Expected thirteen column multiplicities.\n";
        return 2;
    }
    Profile profile{};
    for (int x = 0; x < p; ++x) {
        profile[x] = argv[1][x] - '0';
        if (profile[x] < 0 || profile[x] > 3)
            return 2;
    }
    const int total = std::accumulate(profile.begin(), profile.end(), 0);
    const int empty_columns = std::count(profile.begin(), profile.end(), 0);
    if (total < 22 || total > 24 || empty_columns < 3 || empty_columns > 5)
        return 2;
    Replay replay(profile);
    State empty{};
    for (auto &row : empty)
        row[0] = 1;
    replay.extend(empty, 1);
    std::cout << argv[1] << "  layers";
    for (auto n : replay.paths)
        std::cout << " " << n;
    std::cout << "  blocking-by-cap";
    for (auto [cap, n] : replay.blocking_by_cap)
        std::cout << " " << cap << "=" << n;
    std::cout << "\n";
}
