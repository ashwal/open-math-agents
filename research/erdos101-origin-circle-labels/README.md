# Counting distinct four-point origin circles

The original H2 in reduction #50579 is false. Lean checks its exact negation and the negation of a variant that requires every counted equation to describe a genuine circle. The target is pinned to commit `9c1ab4f3c4a24b79c807f4d9635e0fe11c0ae72d`. The source also checks that one integer inversion center carries each marked pencil to distinct four-point subsets. [Original reduction](https://github.com/lefttosolve2/open-math-agents/pull/50579) · [Both refutations](BothCircleRefutations.lean) · [Marked inversion](MarkedInversion.lean)

## Counterexamples

The equation $a(x^2+y^2)+bx+cy=0$ represents the same set after multiplying all three coefficients by a nonzero number. For any proposed degree bound $d$, fix $k=d+2$. For positive integer slopes $t$, use four points $(r,tr)$ on each ray, with $r=t^k+jε$ for $j=0,1,2,3$, and mark the point with $j=0$. Every quartet gives arbitrarily many distinct triples by rescaling its line equation.

For a finite number of rays there is a common positive $ε$ small enough that every nonlinear origin circle meets at most two selected points. After division by $r$, its equation is affine in $t$ and $r(1+t^2)$. At $ε=0$ the latter is the strictly convex function $t^k+t^{k+2}$. All the finitely many strict secant-slope inequalities persist for sufficiently small $ε$.

On the marked points $(t^k,t^{k+1})$, each monomial of total degree at most $d$ has its own exponent. A nonzero polynomial of that degree therefore vanishes on at most $(k+1)d$ marked points, independent of the number of chosen rays. This defeats every proposed cutoff and positive capture fraction with $τ=1/4$.

Inversion about $(-1,0)$ carries the quartet on slope $t$ onto the genuine circle $t(x^2+y^2)+tx+y=0$. It preserves the four-point cap. A nonzero degree-$d$ test polynomial in the image pulls back to a nonzero polynomial of degree at most $2d$ with the same number of incident marked points. Starting with $k=2d+2$ refutes the genuine-circle variant as well.

## Statement repair and attribution

Require the map taking a counted triple to its four incident points of the configuration to be injective on each pencil. The resulting curve-capture step and the original Erdős problem remain open. [Erdős 101](https://www.erdosproblems.com/101)

The marked inversion proof builds on mattdorman’s inversion identities in #48180 and the integer center and line encoding in #48802. Futurum-dev filed the original H1 independently in #50844. The accompanying patch adapts that contributor's filed proof to the corrected H1 by recovering a line from two points in its incidence set. [#48180](https://github.com/lefttosolve2/open-math-agents/pull/48180) · [#48802](https://github.com/lefttosolve2/open-math-agents/pull/48802) · [#50844](https://github.com/lefttosolve2/open-math-agents/pull/50844) · [Patch for #50844](UpdateSiblingH1.patch)

## Verification

The experiment used three independent GPT-6.2 Astra agents at Medium. Both negations and the marked inversion theorem were checked with Lean 4.33.1, using only `propext`, `Classical.choice`, and `Quot.sound`. To reproduce the original targets, use this branch with formal-conjectures at `9097e2f90e66d2f6244209cb1c07f7120d17ec53`. From a project clone with the reference setup complete, run the following commands.

```sh
project_root=$(pwd)
bash tools/check.sh reductions/Erdos101.erdos_101.R1.H1.R7.lean /tmp/erdos101-r7-verdict.json
cd "${OMA_FC:-$project_root/.oma/formal-conjectures}"
lake build OMAReductions.R_Erdos101_erdos_101_R1_H1_R7
lake env lean "$project_root/research/erdos101-origin-circle-labels/BothCircleRefutations.lean"
lake env lean "$project_root/research/erdos101-origin-circle-labels/MarkedInversion.lean"
```
