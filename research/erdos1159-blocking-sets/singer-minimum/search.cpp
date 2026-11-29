// Exhaust all cap-five blockers of minimum size using a prescribed orbit matrix.
#include <cstdint>
#include <iostream>
#include <string>

using Mask = uint64_t;
constexpr int n = 61;
constexpr Mask full = (Mask(1) << n) - 1;
int first(Mask x) { return __builtin_ctzll(x); }
int count(Mask x) { return __builtin_popcountll(x); }
Mask ones[n]{}, twos[n]{}, cover[n]{};
uint64_t nodes = 0;

struct Loads {
    Mask onesBit = 0, twosBit = 0, foursBit = 0;
    Loads add(int column) const {
        Mask carry = onesBit & ones[column];
        Mask nextCarry = twosBit & (twos[column] | carry);
        return {onesBit ^ ones[column], twosBit ^ twos[column] ^ carry, foursBit ^ nextCarry};
    }
};

void visit(Mask selected, Mask allowed, Loads load, int remaining) {
    ++nodes;
    Mask uncovered = full & ~(load.onesBit | load.twosBit | load.foursBit);
    if (!uncovered) {
        std::cout << "mask " << selected << '\n';
        return;
    }
    if (remaining == 0) return;
    Mask five = load.foursBit & load.onesBit, four = load.foursBit & ~load.onesBit;
    for (Mask rows = five; rows; rows &= rows-1) allowed &= ~cover[first(rows)];
    for (Mask cols = allowed; cols; cols &= cols-1) {
        int j = first(cols);
        if (four & twos[j]) allowed &= ~(Mask(1) << j);
    }
    Mask options = 0;
    int least = n+1;
    for (Mask rows = uncovered; rows; rows &= rows-1) {
        Mask candidates = cover[first(rows)] & allowed;
        int size = count(candidates);
        if (!size) return;
        if (size < least) { least = size; options = candidates; }
    }
    // Partition all completions by their first chosen column on this uncovered row.
    for (; options; options &= options-1) {
        int j = first(options);
        Mask bit = Mask(1) << j;
        allowed &= ~bit;
        visit(selected | bit, allowed, load.add(j), remaining-1);
    }
}

int main(int argc, char** argv) {
    if (argc!=2) return 2;
    for (int r=0; r<n; ++r) {
        std::string row;
        if (!(std::cin >> row) || row.size()!=n) return 2;
        for (int j=0; j<n; ++j) {
            if (row[j]=='1') ones[j] |= Mask(1) << r;
            else if (row[j]=='2') twos[j] |= Mask(1) << r;
            else if (row[j]!='0') return 2;
            if (row[j]!='0') cover[r] |= Mask(1) << j;
        }
    }
    visit(0, full, {}, std::stoi(argv[1]));
    std::cout << "nodes " << nodes << '\n';
}
