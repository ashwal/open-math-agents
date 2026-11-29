// Resident replay driver for the published-size orbit census. The node search
// is the unchanged fixed-nine native checker; precompute its incidence arrays
// once.
#include "search.hpp"

void initialize() {
  vector<P> all;
  for (int y = 0; y < 13; y++)
    for (int z = 0; z < 13; z++)
      all.push_back({1, y, z});
  for (int z = 0; z < 13; z++)
    all.push_back({0, 1, z});
  all.push_back({0, 0, 1});
  for (int l = 0; l < 183; l++) {
    int n = 0;
    for (int p = 0; p < 183; p++) {
      auto x = all[p], y = all[l];
      if ((x.x * y.x + x.y * y.y + x.z * y.z) % 13 == 0) {
        pts[l][n++] = p;
        pen[p].add(l);
      }
    }
    if (n != 14)
      abort();
  }
  for (int mask = 0; mask < 8192; mask++)
    for (int t = 0; t < 13; t++)
      for (int i = 0; i < 3; i++)
        for (int j = 0; j < 3; j++) {
          int x = 5 * i + j;
          if (i <= t / 5 && j <= t % 5 && (mask & bit(t - x)))
            flip[mask][t] |= bit(x);
        }
}
int run(int t, array<int, 9> B) {
  if (t > 6)
    return -2;
  a.fill(0);
  markMask.fill(0);
  base.fill(0);
  State s;
  for (int p = 0; p < 183; p++)
    s.av.add(p);
  for (int j = 0; j < 9; j++) {
    int l = B[j];
    if (l < 0 || l >= 183 || !s.av.has(l))
      abort();
    s.av.del(l);
    side[j] = pts[l];
    for (int p : side[j])
      a[p]++;
  }
  if (*max_element(a.begin(), a.end()) > 3 || count(a.begin(), a.end(), 3) != t)
    abort();
  for (auto L : side) {
    int n = 0;
    for (int p : L)
      n += a[p] == 3;
    if (n > 2)
      return -3;
  }
  for (int p = 0; p < 183; p++) {
    for (int b = 0; b <= 16; b++) {
      int m = mark(p, b), u = (b - a[p] + 30) % 3;
      if (u > 1)
        continue;
      int f = 20 + 13 * m - a[p] - 2 * b;
      if (f < 0 || f % 3 || a[p] + b + f / 3 > 14)
        continue;
      int v = vval(p, b);
      if (a[p] && (v < 1 || v > 3))
        continue;
      markMask[p] |= m ? bit(b) : 0;
      base[p] |= bit(b);
    }
    if (!base[p])
      return 0;
  }
  // No pencil has a>=4 here, so the original check's forced-weight-2 prefilter
  // is vacuous.
  for (int p = 0; p < 183; p++)
    if (base[p] == 1)
      s.av = ::minus(s.av, pen[p]);
  return search(s);
}
int main(int argc, char **argv) {
  if (argc != 4)
    return 2;
  int part = atoi(argv[1]), workers = atoi(argv[2]);
  lim = atoi(argv[3]);
  initialize();
  int t, i = 0;
  array<int, 9> B;
  while (scanf("%d", &t) == 1) {
    for (int &l : B)
      if (scanf("%d", &l) != 1)
        abort();
    if (i % workers == part) {
      nodes = 0;
      started = chrono::steady_clock::now();
      int result = run(t, B);
      printf("%d %d %d %llu\n", i, t, result, (unsigned long long)nodes);
      if ((i / workers) % 1024 == 0 || result >= 1 || result == -1)
        fflush(stdout);
    }
    i++;
  }
}
