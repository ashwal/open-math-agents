import Density

/-! Extract a named third focus with explicit cardinal bound and original degrees. -/
namespace OMA.HigherFocus
open Finset EuclideanGeometry
open scoped Classical

theorem quantitative_third (V Z W : Finset ℝ²) (u v : ℝ²) (Q : Finset Quad) (δ : ℕ) (c : ℝ)
    (hc : 0 < c) (h3 : 3*c < 1) (large : 4 < c*(V.card : ℝ))
    (zsub : Z ⊆ V) (nc : NonCollinearFor 5 (V : Set ℝ²))
    (q0 : ∀ q ∈ Q, q.1 ∈ Z)
    (inj : ∀ q ∈ Q, ∀ r ∈ Q, q.1 = r.1 → q.2.2.1 = r.2.2.1 → q = r)
    (dense : ∀ w ∈ W, δ ≤ (fiber Q w).card)
    (wsize : c*(V.card : ℝ) ≤ W.card) (dsize : c*(V.card : ℝ) ≤ δ)
    (budget : Z.card + W.card + 2*δ ≤ V.card) :
    ∃ z ∈ Z, z ∉ line[ℝ,u,v] ∧ ∃ W' ⊆ W,
      (c^2*(V.card : ℝ)-4*c)/(1-3*c) ≤ W'.card ∧
      ∀ w ∈ W', δ ≤ (fiber Q w).card ∧ ∃ q ∈ Q, q.1 = z ∧ q.2.2.1 = w := by
  let B := V.filter (fun p => p ∈ line[ℝ,u,v])
  have fcap : (Z ∩ B).card ≤ 4 := (card_le_card inter_subset_right).trans (line_le_four nc u v)
  have wpos : 0 < W.card := by
    have hx : (0:ℝ) < W.card := by linarith
    exact_mod_cast hx
  obtain ⟨w0,hw0⟩ := card_pos.mp wpos
  have dZ : δ ≤ Z.card :=
    (dense _ hw0).trans (fiber_color_le Q w0 (fun q => q.1) Z q0 inj)
  have split := card_sdiff_add_card_inter Z B
  have d4 : 4 < δ := by
    have : (4:ℝ) < δ := large.trans_le dsize
    exact_mod_cast this
  obtain ⟨A,hA,hAcard,W',hW',hm,each⟩ :=
    rainbow_extension Q Z W B 1 δ q0 inj dense (by omega)
  obtain ⟨z,rfl⟩ := card_eq_one.mp hAcard
  have hz := hA (mem_singleton_self z)
  obtain ⟨hz0,hzb⟩ := mem_sdiff.mp hz
  have zoff : z ∉ line[ℝ,u,v] := fun h => hzb (mem_filter.mpr ⟨zsub hz0,h⟩)
  refine ⟨z,hz0,zoff,W',hW',?_,fun w hw => ⟨(each w hw).1,(each w hw).2 z (mem_singleton_self _)⟩⟩
  simp only [Nat.choose_one_right] at hm
  have mcast : (W.card : ℝ)*((δ:ℝ)-(Z ∩ B).card) ≤ (((Z \ B).card:ℕ):ℝ)*(W'.card : ℝ) := by
    rw [←Nat.cast_sub (show (Z ∩ B).card ≤ δ by omega)]
    exact_mod_cast (show W.card*(δ-(Z ∩ B).card) ≤ (Z \ B).card*W'.card from hm)
  have splitR : ((Z \ B).card:ℝ) + (Z ∩ B).card = Z.card := by exact_mod_cast split
  have mom : (W.card:ℝ)*((δ:ℝ)-(Z ∩ B).card) ≤ ((Z.card:ℝ)-(Z ∩ B).card)*W'.card := by
    rwa [show (Z.card:ℝ)-(Z ∩ B).card = (Z \ B).card by linarith]
  have npos : (0:ℝ) < V.card := by by_contra! h; nlinarith [mul_nonpos_of_nonneg_of_nonpos hc.le h]
  apply three_focus_density hc npos wsize dsize (by exact_mod_cast budget) (Nat.cast_nonneg _) _ large.le
    (Nat.cast_nonneg _) mom h3
  exact_mod_cast fcap

end OMA.HigherFocus
#print axioms OMA.HigherFocus.quantitative_third
