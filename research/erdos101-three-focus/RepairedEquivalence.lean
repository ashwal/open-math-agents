import Unchanged51305

/-! The degree-preserving canonical three-focus formulation is equivalent to
the two-focus parent. The forward direction uses the patched PR 50899 bridge
and the unchanged H1 proof from PR 51305. -/
open EuclideanGeometry
open scoped Classical

theorem OMA.HigherFocus.repaired_H2_iff_parent :
    OMA.R_Erdos101_erdos_101_R4_H2_R1_H2_R1.H2 ↔
    OMA.R_Erdos101_erdos_101_R4_H2_R1.H2 := by
  refine ⟨OMA.R_Erdos101_erdos_101_R4_H2_R1_H2_R1.main OMA.solution, ?_⟩
  intro h c τ hc hτ
  obtain ⟨N,base⟩ := h (min c τ) (lt_min hc hτ)
  refine ⟨N,?_⟩
  intro V V0 V1 V2 V3 hN nc h0 h1 h2 h3 d01 d02 d03 d12 d13 d23 o ex ey Q inc inj W sub deg joins
  have diff : (0 : ℝ²) ≠ (EuclideanSpace.single 0 (1:ℝ) : ℝ²) := by
    intro he
    have := congrArg (fun v : ℝ² => v 0) he
    simp at this
  have small := base V V0 V1 V2 V3 hN nc h0 h1 h2 h3 d01 d02 d03 d12 d13 d23 Q inc inj
    0 o _ ex diff W sub (fun w hw => ⟨(joins w hw).2.2.2.1,(joins w hw).2.2.2.2.1,
        (mul_le_mul_of_nonneg_right (min_le_right c τ) (Nat.cast_nonneg V.card)).trans (deg w hw)⟩)
  exact small.trans_le (mul_le_mul_of_nonneg_right (min_le_left c τ) (Nat.cast_nonneg V.card))

#print axioms OMA.HigherFocus.repaired_H2_iff_parent
