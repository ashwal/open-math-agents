import Mathlib.Combinatorics.Nullstellensatz
import Mathlib.Tactic

/-! Coefficient constraints in the three homogeneous dual coordinates.
The input consists of homogeneous representatives of the marked points. -/
namespace OMA.ProjectiveGrid
open Finsupp MvPolynomial Finset
open scoped BigOperators

variable {K : Type*} [Field K] [Fintype K]

noncomputable def incidenceForm (p : Fin 3 → K) : MvPolynomial (Fin 3) K :=
  ∑ i, C (p i) * X i

/-- A projective blocker forces every central coefficient of its homogeneous
product to vanish, including sizes exceeding the two-variable top-degree range. -/
theorem projective_certificate (S : Finset (Fin 3 → K))
    (blocked : ∀ w : Fin 3 → K, ∃ p ∈ S, ∑ i, p i * w i = 0)
    (u : Fin 3 →₀ ℕ) (deg : u.degree = S.card) (within : ∀ i, u i < Fintype.card K) :
    coeff u (∏ p ∈ S, incidenceForm p) = 0 := by
  classical
  let f := ∏ p ∈ S, incidenceForm p
  have d : f.totalDegree ≤ S.card := by
    refine (totalDegree_finsetProd S _).trans ?_
    calc
      _ ≤ ∑ _p ∈ S, 1 := by
        apply Finset.sum_le_sum
        intro p _
        apply (totalDegree_finsetSum _ _).trans
        simp only [Finset.sup_le_iff]
        intro i _
        exact (totalDegree_mul _ _).trans (by simp)
      _ = _ := by simp
  by_contra hn
  change coeff u f ≠ 0 at hn
  have hdeg : f.totalDegree = u.degree := le_antisymm (d.trans_eq deg.symm)
    (MvPolynomial.le_totalDegree (MvPolynomial.mem_support_iff.mpr hn))
  obtain ⟨w,_,hw⟩ := combinatorial_nullstellensatz_exists_eval_nonzero f u hn hdeg
    (fun _ => (Finset.univ : Finset K)) (by simpa using within)
  obtain ⟨p,hp,incident⟩ := blocked w
  apply hw
  change eval w (∏ p ∈ S, incidenceForm p) = 0
  rw [map_prod]
  apply Finset.prod_eq_zero hp
  simpa [incidenceForm] using incident

end OMA.ProjectiveGrid
