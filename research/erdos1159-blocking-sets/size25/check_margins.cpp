#include <algorithm>
#include <array>
#include <fstream>
#include <iostream>
#include <set>
using Word = std::array<int, 13>;
int inverse(int x) {
  for (int t = 1; t < 13; ++t)
    if (x * t % 13 == 1)
      return t;
  return 0;
}
bool central(const Word &w, int inf) {
  // The tangent at coordinate 0 becomes infinity under t=1/x.
  // Old infinity is now coordinate 0 and contributes T^inf.
  std::array<int, 25> coeff{};
  coeff[inf] = 1;
  for (int x = 1; x < 13; ++x)
    for (int n = 0; n < w[x]; ++n)
      for (int k = 24; k >= 0; --k)
        coeff[k] = (coeff[k] * inverse(x) + (k ? coeff[k - 1] : 0)) % 13;
  return coeff[12] == 0;
}
Word least(const Word &w) {
  Word best = w;
  for (int a = 0; a < 13; a++)
    if (!w[a])
      for (int b = 0; b < 13; b++)
        if (a != b && !w[b]) {
          Word v;
          for (int i = 0; i < 13; ++i)
            v[i] = w[(13 * 13 + a + (b - a) * i) % 13];
          best = std::min(v, best);
        }
  return best;
}
int main() {
  std::ofstream f("pairs_independent.txt");
  int total = 0;
  for (int inf = 1; inf <= 3; inf++) {
    std::set<Word> reps;
    for (std::array<int, 4> hist :
         {std::array<int, 4>{6, 0, 0, 8}, {5, 0, 3, 6}, {5, 1, 1, 7}}) {
      if (!hist[inf])
        continue;
      --hist[inf];
      hist[0] -= 2;
      Word w{};
      auto it = w.begin() + 2;
      for (int n = 0; n < 4; n++)
        for (int c = 0; c < hist[n]; ++c)
          *it++ = n;
      do {
        if (central(w, inf))
          reps.insert(least(w));
      } while (std::next_permutation(w.begin() + 2, w.end()));
    }
    int count = reps.size() * (reps.size() + 1) / 2;
    std::cout << inf + 1 << " " << reps.size() << " " << count << "\n";
    total += count;
    for (auto i = reps.begin(); i != reps.end(); ++i)
      for (auto j = i; j != reps.end(); ++j) {
        for (int t : *i)
          f << t << " ";
        for (int k = 0; k < 13; ++k)
          f << (*j)[k] << (k == 12 ? "\n" : " ");
      }
  }
  std::cout << "total " << total << "\n";
}
