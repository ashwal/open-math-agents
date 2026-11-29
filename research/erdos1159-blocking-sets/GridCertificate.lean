import Mathlib.Combinatorics.Nullstellensatz
import Mathlib.Algebra.MvPolynomial.CommRing
import Mathlib.Tactic

/-! Leading coefficient constraints for the affine polynomial used to test pencil marginals. -/
namespace OMA.PencilGrid
open Finsupp MvPolynomial Finset
open scoped BigOperators

variable {K : Type*} [Field K] [Fintype K]
abbrev Poly (K : Type*) [CommSemiring K] := MvPolynomial (Fin 2) K

noncomputable def linearPart (p : K × K) : Poly K := X 0 + C p.1 * X 1
noncomputable def affinePart (p : K × K) : Poly K := linearPart p - C p.2

omit [Fintype K] in
private theorem degree_linear (p : K × K) : (linearPart p).totalDegree ≤ 1 := by
  apply (totalDegree_add _ _).trans
  refine max_le (by simp) ?_
  exact (totalDegree_mul _ _).trans (by simp)

private theorem grid_top {f : Poly K} {u : Fin 2 →₀ ℕ} (top : f.totalDegree ≤ u.degree)
    (within : ∀ i, u i < Fintype.card K) (zero : ∀ s : Fin 2 → K, eval s f = 0) :
    coeff u f = 0 := by
  classical
  by_contra nonzero
  have lower := MvPolynomial.le_totalDegree (MvPolynomial.mem_support_iff.mpr nonzero)
  have degree : f.totalDegree = u.degree := le_antisymm top lower
  obtain ⟨s,_,hs⟩ := MvPolynomial.combinatorial_nullstellensatz_exists_eval_nonzero f u nonzero degree
    (fun _ => (Finset.univ : Finset K)) (by simpa using within)
  exact hs (zero s)

/-- Any affine line must be met by an affine point or its selected direction.
The degree and individual-exponent bounds force a zero top coefficient. -/
theorem affine_grid_coefficient (A : Finset (K × K)) (D : Finset K)
    (blocked : ∀ t m : K, m ∈ D ∨ ∃ p ∈ A, p.2 = t + p.1*m)
    (u : Fin 2 →₀ ℕ) (deg : u.degree = A.card+D.card) (within : ∀ i, u i < Fintype.card K) :
    coeff u ((∏ p ∈ A, affinePart p) * ∏ d ∈ D, (X 1 - C d : Poly K)) = 0 := by
  classical
  apply grid_top _ within
  · intro s
    rcases blocked (s 0) (s 1) with hd | ⟨p,hp,hy⟩
    · rw [map_mul, map_prod]
      apply mul_eq_zero_of_right
      rw [map_prod]
      apply Finset.prod_eq_zero hd
      simp
    · rw [map_mul, map_prod]
      apply mul_eq_zero_of_left
      apply Finset.prod_eq_zero hp
      simp [affinePart,linearPart,hy]
  · rw [deg]
    apply (totalDegree_mul _ _).trans
    apply Nat.add_le_add
    · apply (totalDegree_finsetProd _ _).trans
      calc
        _ ≤ ∑ _p ∈ A, 1 := Finset.sum_le_sum fun p _ => (totalDegree_sub_C_le _ _).trans (degree_linear p)
        _ = _ := by simp
    · apply (totalDegree_finsetProd _ _).trans
      calc
        _ ≤ ∑ _d ∈ D, 1 := Finset.sum_le_sum fun _ _ => (totalDegree_sub_C_le _ _).trans (by simp)
        _ = _ := by simp

omit [Fintype K] in
private theorem forget_constants {ι : Type*} (s : Finset ι) (f : ι → Poly K) (a : ι → K)
    (hf : ∀ i, (f i).totalDegree ≤ 1) {u : Fin 2 →₀ ℕ} (hu : u.degree = s.card) :
    coeff u (∏ i ∈ s, (f i - C (a i))) = coeff u (∏ i ∈ s, f i) := by
  classical
  simp_rw [sub_eq_add_neg, ← map_neg]
  rw [Finset.prod_add, coeff_sum, Finset.sum_eq_single s]
  · simp
  · intro t ht ne
    have cardlt := Finset.card_lt_card (Finset.ssubset_iff_subset_ne.mpr ⟨Finset.mem_powerset.mp ht,ne⟩)
    apply MvPolynomial.coeff_eq_zero_of_totalDegree_lt
    change _ < u.degree
    rw [hu]
    have zeroDegree : (∏ i ∈ s \ t, (C (-a i) : Poly K)).totalDegree = 0 := by
      rw [← map_prod C (fun i => -a i) (s \ t), totalDegree_C]
    have small : (∏ i ∈ t, f i).totalDegree ≤ t.card := by
      apply (totalDegree_finsetProd _ _).trans
      simpa using (Finset.sum_le_sum fun i (_ : i ∈ t) => hf i)
    apply lt_of_le_of_lt (totalDegree_mul _ _)
    rw [zeroDegree,add_zero]
    exact small.trans_lt cardlt
  · simp

/-- The ordinate-independent marginal obstruction. The top form depends only
on the abscissae of the affine points and the number of infinity directions. -/
theorem marginal_certificate (A : Finset (K × K)) (D : Finset K)
    (blocked : ∀ t m : K, m ∈ D ∨ ∃ p ∈ A, p.2 = t + p.1*m)
    (u : Fin 2 →₀ ℕ) (deg : u.degree = A.card+D.card) (within : ∀ i, u i < Fintype.card K) :
    coeff u ((∏ p ∈ A, linearPart p) * (X 1 : Poly K)^D.card) = 0 := by
  classical
  let f : (K × K) ⊕ K → Poly K := Sum.elim linearPart (fun _ => X 1)
  let c : (K × K) ⊕ K → K := Sum.elim Prod.snd id
  have changeCoeff := forget_constants (A.disjSum D) f c
    (by intro z; cases z with
        | inl p => exact degree_linear p
        | inr d => simp [f]) (u:=u) (by simpa using deg)
  simp [Finset.prod_disjSum,f,c] at changeCoeff
  exact changeCoeff.symm.trans (affine_grid_coefficient A D blocked u deg within)

end OMA.PencilGrid
