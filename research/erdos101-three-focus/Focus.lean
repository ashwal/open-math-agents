import FormalConjectures.ErdosProblems.«101»

/-! Higher common-neighborhood extraction with exact binomial incidence counts. -/
namespace OMA.HigherFocus
open Finset EuclideanGeometry
open scoped Classical

section Bipartite
variable {X Y : Type*}

noncomputable def common (W : Finset Y) (N : Y → Finset X) (A : Finset X) : Finset Y :=
  W.filter (fun w => A ⊆ N w)

theorem mem_common {W : Finset Y} {N : Y → Finset X} {A : Finset X} {w : Y} :
    w ∈ common W N A ↔ w ∈ W ∧ A ⊆ N w := mem_filter

/-- Count every complete k-by-1 star with its center in W. -/
theorem common_moment (Z : Finset X) (W : Finset Y) (N : Y → Finset X)
    (k : ℕ) (h : ∀ w ∈ W, N w ⊆ Z) :
    ∑ A ∈ Z.powersetCard k, (common W N A).card =
      ∑ w ∈ W, (N w).card.choose k := by
  have one (w : Y) (hw : w ∈ W) :
      ((Z.powersetCard k).filter (fun A => A ⊆ N w)) = (N w).powersetCard k := by
    ext A
    simp only [mem_filter, mem_powersetCard]
    exact ⟨fun hh => ⟨hh.2,hh.1.2⟩, fun hh => ⟨⟨hh.1.trans (h w hw),hh.2⟩,hh.1⟩⟩
  unfold common
  have dc : (∑ w ∈ W, ((Z.powersetCard k).filter (fun A => A ⊆ N w)).card) =
      ∑ A ∈ Z.powersetCard k, (W.filter (fun w => A ⊆ N w)).card :=
    sum_card_bipartiteAbove_eq_sum_card_bipartiteBelow (fun w A => A ⊆ N w)
  rw [←dc]
  exact sum_congr rfl (fun w hw => by rw [one w hw,card_powersetCard])

/-- Exact finite guarantee, with no discarded endpoints or scalar rounding. -/
theorem extract_common (Z : Finset X) (W : Finset Y) (N : Y → Finset X)
    (k δ : ℕ) (hk : k ≤ Z.card) (h : ∀ w ∈ W, N w ⊆ Z) (deg : ∀ w ∈ W, δ ≤ (N w).card) :
    ∃ A ⊆ Z, A.card = k ∧ W.card * δ.choose k ≤
      Z.card.choose k * (common W N A).card := by
  obtain ⟨A,hA,hm⟩ := exists_max_image (Z.powersetCard k) (fun A => (common W N A).card)
    (by rw [←card_pos,card_powersetCard]; exact Nat.choose_pos hk)
  refine ⟨A,(mem_powersetCard.mp hA).1,(mem_powersetCard.mp hA).2,?_⟩
  calc
    W.card * δ.choose k = ∑ w ∈ W, δ.choose k := by simp
    _ ≤ ∑ w ∈ W, (N w).card.choose k :=
        sum_le_sum fun w hw => Nat.choose_le_choose _ (deg w hw)
    _ = ∑ B ∈ Z.powersetCard k, (common W N B).card := (common_moment Z W N k h).symm
    _ ≤ ∑ B ∈ Z.powersetCard k, (common W N A).card := sum_le_sum hm
    _ = Z.card.choose k * (common W N A).card := by simp [card_powersetCard]

/-- Number of k-tuples meeting a specified neighborhood threshold, measured by
the exact excess of the star count above the threshold. -/
theorem popular_sets (Z : Finset X) (W : Finset Y) (N : Y → Finset X)
    (k t : ℕ) (h : ∀ w ∈ W, N w ⊆ Z) :
    (∑ w ∈ W, (N w).card.choose k) ≤
      Z.card.choose k*t + ((Z.powersetCard k).filter (fun A => t < (common W N A).card)).card*(W.card-t) := by
  let U := Z.powersetCard k
  let good := U.filter (fun A => t < (common W N A).card)
  have each (A : Finset X) : (common W N A).card ≤ t +
      (if t < (common W N A).card then W.card-t else 0) := by
    have le := card_le_card (filter_subset (fun w => A ⊆ N w) W)
    change (common W N A).card ≤ W.card at le
    split <;> omega
  rw [←common_moment Z W N k h]
  calc
    _ ≤ ∑ A ∈ U, (t + (if t < (common W N A).card then W.card-t else 0)) :=
      sum_le_sum (fun A _ => each A)
    _ = _ := by
      rw [sum_add_distrib, ←sum_filter]
      simp [U,card_powersetCard]

end Bipartite

abbrev Quad := ℝ² × ℝ² × ℝ² × ℝ²
noncomputable def fiber (Q : Finset Quad) (w : ℝ²) := Q.filter (fun q => q.2.2.1 = w)
noncomputable def neighbors (Q : Finset Quad) (w : ℝ²) := (fiber Q w).image (fun q => q.1)
noncomputable def mapQuad (e : ℝ² ≃ᵃ[ℝ] ℝ²) (q : Quad) : Quad :=
  (e q.1,e q.2.1,e q.2.2.1,e q.2.2.2)

theorem card_neighbors (Q : Finset Quad)
    (inj : ∀ q ∈ Q, ∀ r ∈ Q, q.1 = r.1 → q.2.2.1 = r.2.2.1 → q = r) (w : ℝ²) :
    (neighbors Q w).card = (fiber Q w).card := by
  apply card_image_of_injOn
  intro q hq r hr eq
  obtain ⟨hq,heq⟩ := mem_filter.mp hq
  obtain ⟨hr,her⟩ := mem_filter.mp hr
  exact inj q hq r hr eq (heq.trans her.symm)

theorem affine_fiber (Q : Finset Quad) (e : ℝ² ≃ᵃ[ℝ] ℝ²) (w : ℝ²) :
    fiber (Q.image (mapQuad e)) (e w) = (fiber Q w).image (mapQuad e) := by
  unfold fiber
  rw [filter_image]
  congr 1
  apply filter_congr
  intro q _
  exact e.injective.eq_iff

theorem affine_degree (Q : Finset Quad) (e : ℝ² ≃ᵃ[ℝ] ℝ²) (w : ℝ²) :
    (fiber (Q.image (mapQuad e)) (e w)).card = (fiber Q w).card := by
  rw [affine_fiber]
  apply card_image_of_injective
  rintro ⟨a,b,c,d⟩ ⟨a',b',c',d'⟩ h
  simpa [mapQuad,e.injective.eq_iff] using h

theorem affine_neighbors (Q : Finset Quad) (e : ℝ² ≃ᵃ[ℝ] ℝ²) (w : ℝ²) :
    neighbors (Q.image (mapQuad e)) (e w) = (neighbors Q w).image e := by
  unfold neighbors
  rw [affine_fiber,image_image,image_image]
  rfl

-- Line cap from the H1 proof in PR 51305.
lemma line_collinear (a b : ℝ²) : Collinear ℝ ((line[ℝ, a, b] : AffineSubspace ℝ ℝ²) : Set ℝ²) := by
  rw [collinear_iff_exists_forall_eq_smul_vadd]
  refine ⟨a, b -ᵥ a, ?_⟩
  intro p hp
  obtain ⟨t, rfl⟩ := (mem_affineSpan_pair_iff_exists_lineMap_eq).mp hp
  exact ⟨t, AffineMap.lineMap_apply _ _ _⟩

lemma line_le_four {V : Finset ℝ²} (hnc : NonCollinearFor 5 (V : Set ℝ²)) (a b : ℝ²) :
    (V.filter (fun p => p ∈ line[ℝ, a, b])).card ≤ 4 := by
  by_contra hgt
  push Not at hgt
  obtain ⟨Z, hZsub, hZ5⟩ := Finset.exists_subset_card_eq
    (by omega : 5 ≤ (V.filter (fun p => p ∈ line[ℝ, a, b])).card)
  have hZS : (Z : Set ℝ²) ⊆ (V : Set ℝ²) :=
    Finset.coe_subset.mpr (hZsub.trans (Finset.filter_subset _ V))
  have hZcol : Collinear ℝ (Z : Set ℝ²) :=
    (line_collinear a b).subset (fun p hp => (Finset.mem_filter.mp (hZsub hp)).2)
  exact hnc (Z : Set ℝ²) hZS Z.finite_toSet (by rw [Set.ncard_coe_finset]; exact hZ5) hZcol


theorem edge_blocks_second_focus {V : Finset ℝ²} (hnc : NonCollinearFor 5 (V : Set ℝ²))
    {a b w d z : ℝ²} (ha : a ∈ V) (hb : b ∈ V) (hw : w ∈ V) (hd : d ∈ V) (hz : z ∈ V)
    (distinct : [a,b,w,d,z].Nodup) (hwl : w ∈ line[ℝ,a,b]) (hdl : d ∈ line[ℝ,a,b]) :
    w ∉ line[ℝ,a,z] := by
  intro hwz
  simp only [List.nodup_cons,List.mem_cons,List.not_mem_nil,not_false_eq_true,
    List.nodup_nil,and_true,not_or] at distinct
  have haw : a ≠ w := by tauto
  have hL := affineSpan_pair_eq_of_mem_of_mem_of_ne (left_mem_affineSpan_pair ℝ a z) hwz haw
  have hL' := affineSpan_pair_eq_of_mem_of_mem_of_ne (left_mem_affineSpan_pair ℝ a b) hwl haw
  have hzL : z ∈ line[ℝ,a,b] := by
    rw [← hL',hL]
    exact right_mem_affineSpan_pair _ _ _
  let P : Finset ℝ² := {a,b,w,d,z}
  have sub : P ⊆ V.filter (fun v => v ∈ line[ℝ,a,b]) := by
    intro p hp
    simp only [P,mem_insert,mem_singleton] at hp
    rcases hp with rfl|rfl|rfl|rfl|rfl
    · exact mem_filter.mpr ⟨ha,left_mem_affineSpan_pair _ _ _⟩
    · exact mem_filter.mpr ⟨hb,right_mem_affineSpan_pair _ _ _⟩
    · exact mem_filter.mpr ⟨hw,hwl⟩
    · exact mem_filter.mpr ⟨hd,hdl⟩
    · exact mem_filter.mpr ⟨hz,hzL⟩
  have small := (card_le_card sub).trans (line_le_four hnc a b)
  have sz : P.card = 5 := by
    dsimp [P]
    rcases distinct with ⟨h1,h2⟩
    simp_all
  omega

/-- A forbidden set may include the line through two preassigned foci or
several previous sides. Each w retains its original degree. -/
theorem rainbow_extension (Q : Finset Quad) (Z W B : Finset ℝ²) (k δ : ℕ)
    (q0 : ∀ q ∈ Q, q.1 ∈ Z)
    (inj : ∀ q ∈ Q, ∀ r ∈ Q, q.1 = r.1 → q.2.2.1 = r.2.2.1 → q = r)
    (deg : ∀ w ∈ W, δ ≤ (fiber Q w).card) (hk : k ≤ (Z \ B).card) :
    ∃ A ⊆ Z \ B, A.card = k ∧ ∃ W' ⊆ W,
      W.card * (δ-(Z ∩ B).card).choose k ≤ (Z \ B).card.choose k * W'.card ∧
      ∀ w ∈ W', δ ≤ (fiber Q w).card ∧
        ∀ z ∈ A, ∃ q ∈ Q, q.1 = z ∧ q.2.2.1 = w := by
  let N (w : ℝ²) := neighbors Q w \ B
  have sub (w : ℝ²) : neighbors Q w ⊆ Z := by
    intro z hz
    obtain ⟨q,hq,rfl⟩ := mem_image.mp hz
    exact q0 _ (mem_filter.mp hq).1
  have hN (w : ℝ²) : N w ⊆ Z \ B := fun _ hz =>
    mem_sdiff.mpr ⟨sub w (mem_sdiff.mp hz).1,(mem_sdiff.mp hz).2⟩
  have count (w : ℝ²) (hw : w ∈ W) : δ - (Z ∩ B).card ≤ (N w).card := by
    have hi : neighbors Q w ∩ B ⊆ Z ∩ B := inter_subset_inter_right (sub w)
    have diff := card_sdiff_add_card_inter (neighbors Q w) B
    have hd := deg w hw
    rw [←card_neighbors Q inj] at hd
    have hbd := card_le_card hi
    change δ - (Z ∩ B).card ≤ (neighbors Q w \ B).card
    omega
  obtain ⟨A,hA,sz,hc⟩ := extract_common (Z \ B) W N k (δ-(Z ∩ B).card) hk (fun w _ => hN w) count
  refine ⟨A,hA,sz,common W N A,(fun _ hw => (mem_common.mp hw).1),hc,?_⟩
  intro w hw
  obtain ⟨hw,hs⟩ := mem_common.mp hw
  refine ⟨deg w hw,?_⟩
  intro z hz
  obtain ⟨q,hq,he⟩ := mem_image.mp (mem_sdiff.mp (hs hz)).1
  obtain ⟨hq,hew⟩ := mem_filter.mp hq
  exact ⟨q,hq,he,hew⟩


/-- Each color used as a satellite must supply a different point for every
quadruple through w. -/
theorem fiber_color_le (Q : Finset Quad) (w : ℝ²) (f : Quad → ℝ²) (C : Finset ℝ²)
    (inc : ∀ q ∈ Q, f q ∈ C)
    (inj : ∀ q ∈ Q, ∀ r ∈ Q, f q = f r → q.2.2.1 = r.2.2.1 → q = r) :
    (fiber Q w).card ≤ C.card := by
  have hi : Set.InjOn f (fiber Q w : Set Quad) := by
    intro q hq r hr he
    obtain ⟨hq,eq⟩ := mem_filter.mp hq
    obtain ⟨hr,er⟩ := mem_filter.mp hr
    exact inj q hq r hr he (eq.trans er.symm)
  rw [←card_image_of_injOn hi]
  apply card_le_card
  intro b hb
  obtain ⟨q,hq,rfl⟩ := mem_image.mp hb
  exact inc q (mem_filter.mp hq).1

theorem rainbow_budget (V V0 V1 W V3 : Finset ℝ²)
    (sub0 : V0 ⊆ V) (sub1 : V1 ⊆ V) (subW : W ⊆ V) (sub3 : V3 ⊆ V)
    (h01 : Disjoint V0 V1) (h0w : Disjoint V0 W) (h03 : Disjoint V0 V3)
    (h1w : Disjoint V1 W) (h13 : Disjoint V1 V3) (hw3 : Disjoint W V3)
    (Q : Finset Quad) (w : ℝ²)
    (occ : ∀ q ∈ Q, q.2.1 ∈ V1 ∧ q.2.2.2 ∈ V3)
    (i1 : ∀ q ∈ Q, ∀ r ∈ Q, q.2.1 = r.2.1 → q.2.2.1 = r.2.2.1 → q = r)
    (i3 : ∀ q ∈ Q, ∀ r ∈ Q, q.2.2.2 = r.2.2.2 → q.2.2.1 = r.2.2.1 → q = r) :
    V0.card + W.card + 2*(fiber Q w).card ≤ V.card := by
  have first := fiber_color_le Q w (fun q => q.2.1) V1 (fun q hq => (occ q hq).1) i1
  have last := fiber_color_le Q w (fun q => q.2.2.2) V3 (fun q hq => (occ q hq).2) i3
  have sub : V0 ∪ V1 ∪ W ∪ V3 ⊆ V := union_subset (union_subset (union_subset sub0 sub1) subW) sub3
  have bd := card_le_card sub
  rw [card_union_of_disjoint (by simpa using And.intro h03 (And.intro h13 hw3)),
    card_union_of_disjoint (by simpa using And.intro h0w h1w),card_union_of_disjoint h01] at bd
  omega

/-- The adjacencies to a and the distinct colors alone prohibit w from lying on
the line from a to any other focus z. -/
theorem rainbow_side_free (V V0 V1 V2 V3 : Finset ℝ²)
    (nc : NonCollinearFor 5 (V : Set ℝ²))
    (h0 : V0 ⊆ V) (h1 : V1 ⊆ V) (h2 : V2 ⊆ V) (h3 : V3 ⊆ V)
    (d01 : Disjoint V0 V1) (d02 : Disjoint V0 V2) (d03 : Disjoint V0 V3)
    (d12 : Disjoint V1 V2) (d13 : Disjoint V1 V3) (d23 : Disjoint V2 V3)
    {q : Quad} (q0 : q.1 ∈ V0) (q1 : q.2.1 ∈ V1) (q2 : q.2.2.1 ∈ V2) (q3 : q.2.2.2 ∈ V3)
    (col2 : q.2.2.1 ∈ line[ℝ,q.1,q.2.1]) (col3 : q.2.2.2 ∈ line[ℝ,q.1,q.2.1])
    {z : ℝ²} (hz : z ∈ V0) (hne : q.1 ≠ z) : q.2.2.1 ∉ line[ℝ,q.1,z] := by
  apply edge_blocks_second_focus nc (h0 q0) (h1 q1) (h2 q2) (h3 q3) (h0 hz) _ col2 col3
  have sep {A B : Finset ℝ²} (hd : Disjoint A B) {a b : ℝ²} (ha : a ∈ A) (hb : b ∈ B) :
        a ≠ b := fun he => (disjoint_left.mp hd) ha (he ▸ hb)
  simp [sep d01 q0 q1,sep d02 q0 q2,sep d03 q0 q3,hne,sep d12 q1 q2,sep d13 q1 q3,
    (sep d01 hz q1).symm,sep d23 q2 q3,(sep d02 hz q2).symm,(sep d03 hz q3).symm]

end OMA.HigherFocus

#print axioms OMA.HigherFocus.rainbow_extension
#print axioms OMA.HigherFocus.popular_sets
#print axioms OMA.HigherFocus.rainbow_budget
#print axioms OMA.HigherFocus.rainbow_side_free
#print axioms OMA.HigherFocus.affine_degree
