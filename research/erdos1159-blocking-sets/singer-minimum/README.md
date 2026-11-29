# A minimum cap-five blocker from seven Singer triples in PG(2,13)

For the order-three subgroup of a fixed Singer cycle in PG(2,13), the minimum cardinality of a blocking set with maximum line load five is 21. Exactly 61 labeled sets attain it. The full Singer cycle takes any one of the 61 to all the others.

In the cyclic coordinates of §6 of the March 2026 paper, put (C_i=\{i,i+61,i+122\}) for 0 ≤ i < 61. A minimum set consists of the seven orbits with indices **0, 1, 2, 14, 15, 48, 49**. Its numbers of lines at loads 1, 2, 3, 4, 5 are **126, 36, 0, 9, 12**. Every one of the 21 points lies on six private tangents, so deleting any individual point destroys blocking. All 61 cyclic translates have these properties.

## Reproduce

Run `./verify.sh` with a C++17 compiler and Python 3.10 or later. The verification takes a few seconds, uses no network or external packages, and prints the output in `expected.log`. Set `PYTHON` and `CXX` to choose executables. The search runs in both the paper's coordinates and an independent companion-matrix convention.

## Why the enumeration is exhaustive

For each matrix, the program iterates its projective action starting at (1,0,0) and verifies directly that this is a cycle of length 183 covering all homogeneous points. Its 61st power has 61 orbits of three points. An invariant set is a union of these orbits. The program evaluates the line load of every orbit on every homogeneous line by dot products modulo 13. It verifies that each entry is 0, 1, or 2 and that the 183 line signatures consist of exactly 61 distinct signatures of multiplicity three.

The search starts with no orbits and all 61 columns allowed. Any additional orbit that would exceed cap five on a line is discarded. From an uncovered line signature, every completion must choose one of its still-available incident orbits. The branches partition such completions by the first such orbit chosen in a fixed order. Orbits preceding it in that order are excluded only in that branch and its descendants. Search stops with a witness when every line is covered, or with failure when an uncovered line has no options or the cardinality limit is reached. Loads increase monotonically throughout.

The six-orbit search has no witnesses. The seven-orbit search therefore cannot stop at a smaller blocker, and enumerates all seven-orbit solutions once each. Python checks that the output comprises exactly the cyclic shifts of the displayed mask and rechecks all 183 line intersections and all private tangents for each of the 61 solutions.

## Relation to published work

The unrestricted lower bound 21 and the 21-point geometric configuration are classical. Blokhuis and Brouwer proved the order-13 size bound for nontrivial blockers. A blocker of cap five is nontrivial because a full line has 14 points. [Blokhuis and Brouwer, 1986](https://ir.cwi.nl/pub/1816/1816D.pdf).

Blokhuis, Brouwer and Wilbrink identified this particular 21-point set and its line counts. Section 5.3 describes nine points of an embedded affine plane of order three, together with the twelve pairwise intersections of lines parallel in that embedded plane. The verifier reconstructs this structure directly in the displayed coordinate witness. The authors also establish uniqueness up to isomorphism among non-Rédei minimum examples. Here a 21-point Rédei-type example would require an 8-secant. [Blokhuis, Brouwer and Wilbrink, 2003](https://edoc.hu-berlin.de/server/api/core/bitstreams/953d3af9-f6d2-4dd7-a6b2-d35453fe944f/content).

The March 2026 construction exhibited an inclusion-minimal 33-point blocking set made from eleven Singer triples with loads one through six. The seven listed triples use exactly the matrix and orbit convention of §6 of that paper. This packet provides an explicit subgroup-relative enumeration, a short coordinate witness, and an identification with the classical 21-point configuration. [Minimal Blocking Sets Arising from Joining Some of the Smallest Singer Orbits, §6](https://www.mdpi.com/2227-7390/14/7/1137).
