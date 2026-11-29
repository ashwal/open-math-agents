import Focus

/-! Quantitative density consequence of rainbow extension and color budgeting. -/
namespace OMA.HigherFocus

/-- The surviving common neighborhood has asymptotic coefficient c²/(1−3c).
The inputs are the cardinal inequalities furnished by the finite lemmas. -/
theorem three_focus_density {c n w δ f z m : ℝ} (hc : 0 < c) (hn : 0 < n)
    (hs : c*n ≤ w) (hd : c*n ≤ δ) (hbudget : z+w+2*δ ≤ n)
    (hf : 0 ≤ f) (hf4 : f ≤ 4) (hlarge : 4 ≤ c*n) (hm : 0 ≤ m)
    (hmoment : w*(δ-f) ≤ (z-f)*m) (hc3 : 3*c < 1) :
    (c^2*n-4*c)/(1-3*c) ≤ m := by
  apply (div_le_iff₀ (by linarith : 0 < 1-3*c)).mpr
  have nonneg : 0 ≤ c*n := mul_nonneg hc.le hn.le
  have factor : 0 ≤ c*n-4 := by linarith
  have lower : c*n*(c*n-4) ≤ w*(δ-f) :=
    mul_le_mul hs (by linarith) factor (le_trans nonneg hs)
  have upper : (z-f)*m ≤ ((1-3*c)*n)*m :=
    mul_le_mul_of_nonneg_right (by nlinarith) hm
  have mid := (lower.trans hmoment).trans upper
  have cancel : n*(c^2*n-4*c) ≤ n*(m*(1-3*c)) := by nlinarith only [mid]
  exact (mul_le_mul_iff_right₀ hn).mp cancel

end OMA.HigherFocus
#print axioms OMA.HigherFocus.three_focus_density
