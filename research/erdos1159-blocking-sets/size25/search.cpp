// Exact bound propagation. Input is a sequence of 13 column and 13 row loads.
#include <array>
#include <cstdint>
#include <cstdlib>
#include <iostream>
#include <stdexcept>
#include <vector>

using Mask = unsigned __int128;
using Margins = std::array<int, 13>;
Mask bit(int i) { return Mask(1) << i; }
int first(Mask m) {
  uint64_t low = static_cast<uint64_t>(m);
  return low ? __builtin_ctzll(low)
             : 64 + __builtin_ctzll(static_cast<uint64_t>(m >> 64));
}
int count(Mask m) {
  return __builtin_popcountll(static_cast<uint64_t>(m)) +
         __builtin_popcountll(static_cast<uint64_t>(m >> 64));
}

struct Bound {
  Mask mask;
  int lower, upper, chosen, undecided;
};

struct Search {
  std::vector<Bound> bounds;
  std::array<std::vector<int>, 128> affected;
  std::array<int, 128> trail;
  int variables = 0, depth = 0;
  Mask undecided = 0, selected = 0, excluded = 0;
  uint64_t nodes = 0;

  Mask newVariable() {
    if (variables >= 127)
      throw std::runtime_error("unexpected variable count");
    return bit(variables++);
  }
  void add(Mask m, int lo, int hi) {
    int i = bounds.size();
    bounds.push_back({m, lo, hi, 0, count(m)});
    for (; m; m &= m - 1)
      affected[first(m)].push_back(i);
  }

  // Apply forced choices. Keep a reversible record even when propagation fails.
  bool propagate(Mask yes, Mask no) {
    while (yes || no) {
      if ((yes & no) || (yes & excluded) || (no & selected))
        return false;
      yes &= undecided;
      no &= undecided;
      if (!(yes || no))
        break;
      bool value = bool(yes);
      Mask b = value ? yes & -yes : no & -no;
      int v = first(b);
      if (value) {
        yes ^= b;
        selected |= b;
      } else {
        no ^= b;
        excluded |= b;
      }
      undecided ^= b;
      trail[depth++] = v;
      for (int i : affected[v]) {
        --bounds[i].undecided;
        bounds[i].chosen += value;
      }
      for (int i : affected[v]) {
        const auto &g = bounds[i];
        int need = g.lower - g.chosen;
        if (g.undecided < need || g.chosen > g.upper)
          return false;
        if (!g.undecided)
          continue;
        if (g.chosen == g.upper)
          no |= g.mask & undecided;
        else if (g.undecided == need)
          yes |= g.mask & undecided;
      }
    }
    return true;
  }
  void undo(int stop) {
    while (depth > stop) {
      int v = trail[--depth];
      Mask b = bit(v);
      bool wasChosen = bool(selected & b);
      for (int i : affected[v]) {
        ++bounds[i].undecided;
        bounds[i].chosen -= wasChosen;
      }
      if (wasChosen)
        selected ^= b;
      else
        excluded ^= b;
      undecided |= b;
    }
  }
  bool visit() {
    ++nodes;
    int best = -1, leastSlack = 128;
    for (int i = 0; i < int(bounds.size()); ++i) {
      const auto &g = bounds[i];
      int need = g.lower - g.chosen;
      if (need <= 0)
        continue;
      int slack = g.undecided - need;
      if (slack < leastSlack) {
        best = i;
        leastSlack = slack;
      }
    }
    // Setting all remaining variables to zero gives a solution.
    if (best < 0)
      return true;
    Mask options = bounds[best].mask & undecided;
    int entry = depth;
    while (options) {
      Mask b = options & -options;
      options ^= b;
      int before = depth;
      if (propagate(b, 0) && visit())
        return true;
      undo(before);
      if (!propagate(0, b))
        break;
      if (bounds[best].chosen >= bounds[best].lower) {
        if (visit())
          return true;
        break;
      }
      options &= undecided;
    }
    undo(entry);
    return false;
  }
  bool solve(const Margins &columns, const Margins &rows, int size, int cap) {
    int intersection = size;
    std::array<Mask, 13> vertical{}, horizontal{};
    std::array<std::array<Mask, 13>, 13> oblique{};
    for (int x = 0; x < 13; ++x) {
      intersection -= columns[x];
      if (!columns[x])
        continue;
      for (int y = 0; y < 13; ++y)
        if (rows[y]) {
          Mask b = newVariable();
          vertical[x] |= b;
          horizontal[y] |= b;
          for (int m = 1; m < 13; ++m)
            oblique[m][(y - m * x + 169) % 13] |= b;
        }
    }
    for (int i = 0; i < 13; ++i) {
      if (columns[i])
        add(vertical[i], columns[i], columns[i]);
      if (rows[i])
        add(horizontal[i], rows[i], rows[i]);
    }
    Mask infinity = 0;
    for (int m = 1; m < 13; ++m) {
      Mask b = newVariable();
      infinity |= b;
      for (int intercept = 0; intercept < 13; ++intercept)
        add(oblique[m][intercept] | b, 1, cap);
    }
    add(infinity, intersection - 2, intersection - 2);
    undecided = bit(variables) - 1;
    Mask yes = 0, no = 0;
    for (const auto &g : bounds) {
      if (g.undecided < g.lower || g.upper < 0)
        return false;
      if (g.lower == g.undecided)
        yes |= g.mask;
      if (g.upper == 0)
        no |= g.mask;
    }
    return propagate(yes, no) && visit();
  }
};

int main(int argc, char **argv) {
  if (argc != 3)
    return 2;
  int size = std::atoi(argv[1]), cap = std::atoi(argv[2]);
  Margins columns, rows;
  while (std::cin >> columns[0]) {
    for (int i = 1; i < 13; ++i)
      if (!(std::cin >> columns[i]))
        return 2;
    for (int &n : rows)
      if (!(std::cin >> n))
        return 2;
    Search s;
    bool sat = s.solve(columns, rows, size, cap);
    std::cout << (sat ? "SAT" : "UNSAT") << ' ' << s.nodes;
    if (sat)
      std::cout << ' ' << static_cast<uint64_t>(s.selected >> 64) << ' '
                << static_cast<uint64_t>(s.selected);
    std::cout << '\n';
  }
  return !std::cin.eof();
}
