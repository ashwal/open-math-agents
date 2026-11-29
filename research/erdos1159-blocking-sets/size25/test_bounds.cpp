// Tests only the generic bound propagation search, including backtracking.
#define main originalMain
#include "search.cpp"
#undef main
#include <random>
int main() {
  std::mt19937 ran(23);
  int satCount = 0;
  for (int k = 0; k < 16000; ++k) {
    Search s;
    int n = 3 + ran() % 10, m = 2 + ran() % 19;
    Mask all = bit(n) - 1;
    s.variables = n;
    s.undecided = all;
    for (int j = 0; j < m; ++j) {
      Mask mask = Mask(ran()) & all;
      int sz = count(mask);
      int lo = ran() % (sz + 1), hi = lo + ran() % (sz - lo + 1);
      s.add(mask, lo, hi);
    }
    bool brute = false;
    for (Mask b = 0; b <= all; ++b) {
      bool ok = true;
      for (const auto &g : s.bounds) {
        int t = count(b & g.mask);
        if (t < g.lower || t > g.upper) {
          ok = false;
          break;
        }
      }
      if (ok) {
        brute = true;
        break;
      }
    }
    Mask yes = 0, no = 0;
    for (auto &g : s.bounds) {
      if (g.lower == g.undecided)
        yes |= g.mask;
      if (!g.upper)
        no |= g.mask;
    }
    bool native = s.propagate(yes, no) && s.visit();
    if (brute != native)
      return 1;
    if (native) {
      ++satCount;
      for (auto &g : s.bounds)
        if (count(s.selected & g.mask) < g.lower ||
            count(s.selected & g.mask) > g.upper)
          return 1;
    }
  }
  std::cout << "verified 16000 brute-force bounded-Boolean systems; "
            << satCount << " SAT\n";
}
