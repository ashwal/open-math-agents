import GeneralFocus
/-! Adding a uniform absolute integer degree lower bound to PR #50899 H2 remains insufficient. -/
namespace ManyFocus
open EuclideanGeometry ThreeFocus
open scoped Classical

def AbsoluteH2 (D : ℕ) : Prop :=
  ∀ c' : ℝ, 0 < c' → ∃ N : ℕ,
    ∀ V V0 V1 V2 V3 : Finset ℝ², N ≤ V.card → NonCollinearFor 5 (V : Set ℝ²) →
      V0 ⊆ V → V1 ⊆ V → V2 ⊆ V → V3 ⊆ V →
      Disjoint V0 V1 → Disjoint V0 V2 → Disjoint V0 V3 →
      Disjoint V1 V2 → Disjoint V1 V3 → Disjoint V2 V3 →
      (0 : ℝ²) ∈ V0 →
      (EuclideanSpace.single 0 (1 : ℝ) : ℝ²) ∈ V0 →
      (EuclideanSpace.single 1 (1 : ℝ) : ℝ²) ∈ V0 →
      ∀ Q : Finset (ℝ² × ℝ² × ℝ² × ℝ²),
        (∀ q ∈ Q, q.1 ∈ V0 ∧ q.2.1 ∈ V1 ∧ q.2.2.1 ∈ V2 ∧ q.2.2.2 ∈ V3 ∧
          line[ℝ, q.1, q.2.1] ∈ linesWithPointsFor 4 (V : Set ℝ²) ∧
          q.2.2.1 ∈ line[ℝ, q.1, q.2.1] ∧ q.2.2.2 ∈ line[ℝ, q.1, q.2.1]) →
        (∀ q ∈ Q, ∀ r ∈ Q, (q.1 = r.1 ∧ q.2.1 = r.2.1) ∨ (q.1 = r.1 ∧ q.2.2.1 = r.2.2.1) ∨
          (q.1 = r.1 ∧ q.2.2.2 = r.2.2.2) ∨ (q.2.1 = r.2.1 ∧ q.2.2.1 = r.2.2.1) ∨
          (q.2.1 = r.2.1 ∧ q.2.2.2 = r.2.2.2) ∨ (q.2.2.1 = r.2.2.1 ∧ q.2.2.2 = r.2.2.2) →
          q = r) →
        ∀ W2' : Finset ℝ², W2' ⊆ V2 →
          (∀ w ∈ W2', D ≤ (Q.filter (fun q => q.2.2.1 = w)).card) →
        (∀ w ∈ W2', w 0 ≠ 0 ∧ w 1 ≠ 0 ∧ w 0 + w 1 ≠ 1 ∧
            (∃ q ∈ Q, q.1 = (0 : ℝ²) ∧ q.2.2.1 = w) ∧
            (∃ q ∈ Q, q.1 = (EuclideanSpace.single 0 (1 : ℝ) : ℝ²) ∧ q.2.2.1 = w) ∧
            (∃ q ∈ Q, q.1 = (EuclideanSpace.single 1 (1 : ℝ) : ℝ²) ∧ q.2.2.1 = w)) →
          (W2'.card : ℝ) < c' * (V.card : ℝ)


/-- Even a minimum neighborhood degree prescribed in advance cannot force sparsity. -/
theorem refute_absolute (D : ℕ) : ¬ AbsoluteH2 D := by
  classical
  intro claim
  let k := max 3 D
  let c : ℝ := 1 / (3*(k:ℝ)+1)
  have hc : 0 < c := by dsimp [c]; positivity
  obtain ⟨N,bound⟩ := claim c hc
  let n := N+1
  obtain ⟨C⟩ := complete_bipartite k n
  have hn : N ≤ C.V.card := by rw [C.cardV]; dsimp [n]; nlinarith
  have hk : 3 ≤ k := le_max_left _ _
  obtain ⟨a0,a1,a2⟩ := C.triangle hk
  have low (w) (hw : w ∈ C.V2) : D ≤ (C.Q.filter (fun q => q.2.2.1 = w)).card := by
    rw [C.degree w hw]; exact le_max_right _ _
  have bad := bound C.V C.V0 C.V1 C.V2 C.V3 hn C.fiveFree C.s0 C.s1 C.s2 C.s3
    C.d01 C.d02 C.d03 C.d12 C.d13 C.d23 a0 a1 a2 C.Q C.rows C.pairInj C.V2 Finset.Subset.rfl low (by
    intro w hw
    obtain ⟨hx,hy,hxy⟩ := C.off hk w hw
    exact ⟨hx,hy,hxy,C.complete _ a0 _ hw,C.complete _ a1 _ hw,C.complete _ a2 _ hw⟩)
  rw [C.card2,C.cardV] at bad
  change (n:ℝ) < 1/(3*(k:ℝ)+1)*(↑(k+(2*k+1)*n : ℕ):ℝ) at bad
  push_cast at bad
  have den : 0 < 3*(k:ℝ)+1 := by positivity
  rw [one_div_mul_eq_div, lt_div_iff₀ den] at bad
  have kn : (k:ℝ) ≤ (k:ℝ)*n := by
    have one : (1:ℝ) ≤ n := by exact_mod_cast (show 1 ≤ n by dsimp [n]; omega)
    simpa using (mul_le_mul_of_nonneg_left one (Nat.cast_nonneg k : 0 ≤ (k:ℝ)))
  nlinarith
end ManyFocus
#print axioms ManyFocus.refute_absolute
