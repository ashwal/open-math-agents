#include <algorithm>
#include <array>
#include <cstdint>
#include <cstdio>
#include <vector>
using namespace std;
using M = unsigned __int128;
int count(M m) {
  return __builtin_popcountll(uint64_t(m)) +
         __builtin_popcountll(uint64_t(m >> 64));
}
M bit(int i) { return M(1) << i; }
struct Bound {
  M mask;
  int lo, hi;
};
vector<Bound> cons;
uint64_t nodes;
M solution;
bool visit(M pos, M neg) {
  ++nodes;
  M add, del, best;
  int score;
  do {
    add = del = best = 0;
    score = 100;
    for (const auto &c : cons) {
      int p = count(c.mask & pos);
      if (p > c.hi)
        return false;
      M opts = c.mask & ~(pos | neg);
      if (!opts) {
        if (p < c.lo)
          return false;
        continue;
      }
      if (p == c.hi) {
        del |= opts;
        continue;
      }
      int k = c.lo - p;
      if (k <= 0)
        continue;
      int n = count(opts);
      if (n < k)
        return false;
      if (n == k) {
        add |= opts;
        continue;
      }
      if (n - k < score) {
        score = n - k;
        best = opts;
      }
    }
    if (add & del)
      return false;
    pos |= add;
    neg |= del;
  } while (add | del);
  if (!best) {
    solution = pos;
    return true;
  }
  while (best) {
    M b = best & -best;
    best ^= b;
    if (visit(pos | b, neg))
      return true;
    neg |= b;
  }
  return false;
}
int main() {
  int rx[13], ry[13];
  while (scanf("%d", rx) == 1) {
    for (int i = 1; i < 13; i++)
      if (scanf("%d", rx + i) != 1)
        return 2;
    for (int i = 0; i < 13; i++)
      if (scanf("%d", ry + i) != 1)
        return 2;
    cons.clear();
    int r = 25;
    M xb[13]{}, yb[13]{}, sb[13][13]{}, exc = 0;
    int k = 0;
    for (int x = 0; x < 13; x++) {
      r -= rx[x];
      if (rx[x])
        for (int y = 0; y < 13; y++)
          if (ry[y]) {
            M v = bit(k++);
            xb[x] |= v;
            yb[y] |= v;
            for (int m = 1; m < 13; m++)
              sb[m][(y - m * x + 169) % 13] |= v;
          }
    }
    for (int i = 0; i < 13; i++) {
      if (rx[i])
        cons.push_back({xb[i], rx[i], rx[i]});
      if (ry[i])
        cons.push_back({yb[i], ry[i], ry[i]});
    }
    for (int m = 1; m < 13; m++) {
      M v = bit(k++);
      exc |= v;
      for (int b = 0; b < 13; b++)
        cons.push_back({sb[m][b] | v, 1, 4});
    }
    cons.push_back({exc, r - 2, r - 2});
    nodes = 0;
    bool sat = visit(0, 0);
    printf("%s %llu\n", sat ? "SAT" : "UNSAT", (unsigned long long)nodes);
    fflush(stdout);
  }
}
