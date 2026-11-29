# Three fixed foci in the Erdős 101 rainbow reduction

The original H2 is false. For every positive integer $r$ there is a real planar configuration of $7r+3$ points with three canonical foci and $r$ common neighbors. No five points are collinear. The $3r$ selected four-point lines each contain one point from each of four disjoint classes. Every pair of coordinates identifies its ordered quadruple. The Lean proof uses the fixed density $1/10$. Restoring the degree assumption inherited from the parent gives a statement equivalent to Erdős 101. [Original reduction](https://github.com/lefttosolve2/open-math-agents/pull/50899) · [Full equivalence](RootEquivalence.lean)

## Counterexamples

Place the three foci and the common neighbors on a parabola, so each line through two base points contains exactly those two. For every focus–neighbor pair, place two private points on its line. At each insertion avoid the finite set of intersections with every other line already determined by two points. Each designated line ends with exactly four points. Every neighbor lies on three selected lines and avoids the three sides of the focal triangle. [Exact refutation](ThreeFocusRefutation.lean)

The construction realizes the complete bipartite graph on $k$ foci and $r$ neighbors with exactly $k+(2k+1)r$ ambient points, $kr$ quadruples and degree $k$ at every neighbor. For $k\ge3$ the foci include the canonical triangle. Given any fixed minimum degree $D$, take $k=\max(3,D)$ and let $r$ grow. The neighbors occupy at least a fraction $1/(3k+1)$ for every positive $r$. [Complete construction](GeneralFocus.lean) · [Fixed-degree refutation](AbsoluteDegree.lean)

## Growing degree at a positive fraction of points

There is one sequence of canonical configurations with strictly increasing size $n$. For every fixed $c<1/10$, eventually at least $cn$ points are common neighbors of the three foci. For every fixed $\alpha<1$, eventually each of those neighbors lies on at least $n^\alpha$ distinct rainbow four-point lines. In particular, replacing the linear degree condition by $\delta n^\alpha$ leaves H2 false, even with the same density $1/11$ and $\delta=1$ for all exponents. [Sequence theorem](GrowingThreeFocus.lean#L1082) · [Exact power-threshold refutation](GrowingThreeFocus.lean#L1131)

Start with the global four-point-line lower construction of Solymosi and Stojaković. Color the points, retain rainbow lines, and iteratively remove low-degree points. Mark the largest surviving color class $W$. Add three generic foci and two private points on each new focus–neighbor line. This preserves the previous four-point lines and all six pair-uniqueness conditions. The final size satisfies $n\le10|W|+3$, and affine normalization preserves each marked degree. The proof imports Jwolf52's formal construction and pruning lemmas. The stronger global lower bound had already been formalized in #1641. The new conclusion concerns common neighbors of the three prescribed foci. [Published construction](https://arxiv.org/abs/1107.0327) · [Pinned Lean inputs](https://github.com/Jwolf52/open-math-agents/tree/c20279342c6b3958160c30ea1865b7a8df503385/research/erdos101-rainbow) · [Earlier project formalization](https://github.com/lefttosolve2/open-math-agents/pull/1641)

A quantitative transfer preserves the known global lower rate. For some fixed $C>0$, a strictly increasing sequence of canonical configurations has at least $n/11$ common neighbors, each of degree at least

$$
\frac{n}{2048}\exp(-C\sqrt{\log n}).
$$

On the same sequence, any fixed $\varepsilon>0$ eventually permits $n\exp(-(C+\varepsilon)\sqrt{\log n})$ as the degree bound. The finite transfer starts from any five-free set with $m$ points and $t$ four-point lines. For $m\ge4$ and $t>0$, the constructed configuration has size at most $7m+3$ and marked degree at least $\lfloor t/(128m)\rfloor$. The global lower bound comes from Genbox's proof of the Solymosi–Stojaković theorem in #1641. [Near-linear sequence](NearLinearDegree.lean#L363) · [Refutation for dominated degree thresholds](NearLinearDegree.lean#L405) · [Global input](https://github.com/lefttosolve2/open-math-agents/blob/2081b45cec7c395596128d4012d31db77785628b/proofs/Erdos588.erdos_588.variants.solymosi_stojakovic.lean#L624)

### Every sufficiently large prescribed size

For every sufficiently large integer $N$ there is a configuration of **exactly $N$ points**. At least $N/11$ points are common neighbors of the three canonical foci, and the degree of each is at least

$$
\frac{N}{39936}\exp(-C\sqrt{\log N}).
$$

Here $C$ is an absolute constant from the global lower bound. For each fixed density $c<1/10$ one may keep that same $C$ with a prefactor depending on $c$. A single family also attains every such density eventually and has degree at least $N\exp(-(C+\varepsilon)\sqrt{\log N})$ eventually for every fixed $\varepsilon>0$. The positive linear degree threshold is still open. [Explicit $1/11$ theorem](PrescribedSize.lean#L691) · [Simultaneous exact-size theorem](PrescribedSize.lean#L657)

Use disjoint generic translations of the pruned rainbow set. Translation vectors avoid the finitely many lines determined by pairs of differences, so no triple with vertices from two copies becomes collinear. Every original marked degree survives. Plant three shared foci after selecting the number of copies, then pad the remaining size with generic points. Lemma 2 of Ábrego and Fernández-Merchant gives a related generic-copy construction. The earlier global formalization #1641 also includes unmarked padding. [Exact degree counts under copying](PrescribedSize.lean#L313) · [Ábrego and Fernández-Merchant](https://www.csun.edu/~ba70714/publications/Similar01.pdf) · [Prior padding lemma](https://github.com/lefttosolve2/open-math-agents/blob/2081b45cec7c395596128d4012d31db77785628b/proofs/Erdos588.erdos_588.variants.solymosi_stojakovic.lean#L258)

## What the parent supplies

The merged two-focus parent requires each selected neighbor to occur in at least $\delta |V|$ quadruples for a fixed positive $\delta$. Restricting the set of neighbors preserves their degrees in the full family of quadruples. The affine change of coordinates maps each incidence fiber bijectively to its image. The repair carries that degree into H2, and the existing H1 proof compiles unchanged. [Parent reduction](https://github.com/lefttosolve2/open-math-agents/pull/46154) · [One-file repair](https://github.com/ashwal/open-math-agents/commit/ab3479e6311ddc7066d546d0f67cd168596f2df6) · [Previously submitted H1](https://github.com/lefttosolve2/open-math-agents/pull/51305)

The repaired H2 implies the exact Erdős 101 statement by composing the existing rainbow, two-focus and third-focus extractions. Conversely, let $M(n)$ be the maximum number of four-point lines among $n$ points with no five collinear. Each selected rainbow quadruple determines its own four-point line. If each member of $W$ occurs in at least $\delta n$ quadruples, then $|W|\delta n\le |Q|\le M(n)$. The Erdős estimate $M(n)=o(n^2)$ gives $|W|=o(n)$. Lean verifies both implications without assuming either assertion. [Equivalence](RootEquivalence.lean) · [Reverse implication](RootReverse.lean) · [Rainbow extraction](https://github.com/lefttosolve2/open-math-agents/pull/42326) · [Two-focus extraction](https://github.com/lefttosolve2/open-math-agents/pull/47262)

The repaired H2 is also equivalent to its immediate two-focus parent. The earlier three-pencil sparsity hypothesis in #42097 implies the repaired H2 using the canonical triangle sides established in #42607. [Parent equivalence](RepairedEquivalence.lean) · [Three-pencil implication](Bridge.lean) · [Three-pencil reduction](https://github.com/lefttosolve2/open-math-agents/pull/42097) · [Canonical triangle](https://github.com/lefttosolve2/open-math-agents/pull/42607)

## A stronger extraction estimate

Let $n=|V|$. Suppose at least $cn$ common neighbors each lie on at least $cn$ selected rainbow quadruples. Under the parent's disjoint-color and pair-uniqueness hypotheses, when $cn>4$ a third focus off the line through the first two has at least

$$
\frac{c^2n-4c}{1-3c}
$$

common neighbors. Each retains its original quadruple degree. A neighbor incident to a rainbow line through one focus automatically lies off the side from that focus to any other focus. Otherwise the side would contain the four distinct colors and a fifth point. For a neighbor of degree $d$, each of its two auxiliary colors supplies $d$ distinct points. This gives $|V_0|+|W|+2d\le n$. The focus color also supplies $d$ distinct partners, so $c\le1/4$. [Quantitative extraction](Third.lean) · [Finite incidence and color bounds](Focus.lean) · [Density inequality](Density.lean)

The arbitrary-$k$ counting step is the classical star count from the Kővári–Sós–Turán argument. The refinement uses the available colors and automatic side avoidance in this rainbow configuration. The basic third-focus extraction was already submitted in #51305. A related project note by Alewawa on #44153 uses finite avoidance to plant parallel triples. [Kővári–Sós–Turán](https://doi.org/10.4064/cm-3-1-50-57) · [Previously submitted H1](https://github.com/lefttosolve2/open-math-agents/pull/51305) · [Related four-direction reduction](https://github.com/lefttosolve2/open-math-agents/pull/44153)

## Reproduction

Use Lean 4.33.1 and a built checkout of formal-conjectures at `9097e2f90e66d2f6244209cb1c07f7120d17ec53`. From the root of this research checkout, obtain the exact files below. The original reduction and its ancestors are already in this tree. The runner checks the input Git blobs and compiles the two H2 definitions separately. It gives the exported proof declarations in #42326 and #47262 distinct names so that both can be imported alongside #51305.

```sh
scratch=$(mktemp -d)
curl -fL https://raw.githubusercontent.com/ashwal/open-math-agents/ab3479e6311ddc7066d546d0f67cd168596f2df6/reductions/Erdos101.erdos_101.R4.H2.R1.H2.R1.lean -o "$scratch/repair.lean"
curl -fL https://raw.githubusercontent.com/lefttosolve2/open-math-agents/9b20d7e3923599744553dc80a1a85975a24331ad/proofs/Erdos101.erdos_101.R4.H2.R1.H2.R1.H1.lean -o "$scratch/third-focus.lean"
curl -fL https://raw.githubusercontent.com/lefttosolve2/open-math-agents/04d88251eeeb76239bed9bdb7757b43991a3ef25/proofs/Erdos101.erdos_101.R4.H2.R1.H1.lean -o "$scratch/two-focus.lean"
python3 research/erdos101-three-focus/verify.py /path/to/formal-conjectures "$scratch/repair.lean" "$scratch/third-focus.lean" "$scratch/two-focus.lean"
```

To include the growing-degree result, fetch its two pinned inputs and pass them to the same runner.

```sh
curl -fL https://raw.githubusercontent.com/Jwolf52/open-math-agents/c20279342c6b3958160c30ea1865b7a8df503385/research/erdos101-rainbow/Spheres.lean -o "$scratch/Spheres.lean"
curl -fL https://raw.githubusercontent.com/Jwolf52/open-math-agents/c20279342c6b3958160c30ea1865b7a8df503385/research/erdos101-rainbow/Rainbow.lean -o "$scratch/Rainbow.lean"
python3 research/erdos101-three-focus/verify.py /path/to/formal-conjectures "$scratch/repair.lean" "$scratch/third-focus.lean" "$scratch/two-focus.lean" --growth-inputs "$scratch/Spheres.lean" "$scratch/Rainbow.lean"
```

To verify both near-linear bounds, including every prescribed large size, supply the pinned proof from PR 1641. The runner builds its Erdős 588 import.

```sh
curl -fL https://raw.githubusercontent.com/lefttosolve2/open-math-agents/2081b45cec7c395596128d4012d31db77785628b/proofs/Erdos588.erdos_588.variants.solymosi_stojakovic.lean -o "$scratch/PR1641.lean"
python3 research/erdos101-three-focus/verify.py /path/to/formal-conjectures "$scratch/repair.lean" "$scratch/third-focus.lean" "$scratch/two-focus.lean" --growth-inputs "$scratch/Spheres.lean" "$scratch/Rainbow.lean" --rate-input "$scratch/PR1641.lean"
```

The audited theorems use only `propext`, `Classical.choice` and `Quot.sound`. The repaired sparsity estimate and Erdős 101 remain open. [Erdős 101](https://www.erdosproblems.com/101)
