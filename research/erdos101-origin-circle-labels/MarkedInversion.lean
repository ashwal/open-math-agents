import OMAReductions.R_Erdos101_erdos_101_R1_H1_R7

/-!
One integer center preserves every marked pencil and separates the circles even
by their incident configuration points. The bounded-center construction, line
normalization, and inverse-injectivity proofs below are from public PR 48802.
The generalized-circle cap includes the zero quadratic coefficient.
-/

namespace OMA.MarkedOriginCircles

open EuclideanGeometry
open scoped Classical Finset
open Finset

-- Imported ancestor geometry from the public R8 reduction, inlined for checker rules.
/-- Positive squared Euclidean distance for distinct points `p ≠ o` in `ℝ²`. -/
lemma sq_dist_pos {o p : ℝ²} (hpo : p ≠ o) :
    0 < (p 0 - o 0) ^ 2 + (p 1 - o 1) ^ 2 := by
  have hne : p 0 - o 0 ≠ 0 ∨ p 1 - o 1 ≠ 0 := by
    by_contra h
    push Not at h
    apply hpo
    ext i
    fin_cases i
    · change p 0 = o 0; linarith [h.1]
    · change p 1 = o 1; linarith [h.2]
  rcases hne with h0 | h1
  · exact add_pos_of_pos_of_nonneg (sq_pos_of_ne_zero h0) (sq_nonneg _)
  · exact add_pos_of_nonneg_of_pos (sq_nonneg _) (sq_pos_of_ne_zero h1)

/-- Unit-circle inversion centered at `o` is nonvanishing and involutive on `ℝ² \ {o}`. -/
theorem inversion_involutive {o p : ℝ²} (hpo : p ≠ o) :
    let q : ℝ² := (((p 0 - o 0) ^ 2 + (p 1 - o 1) ^ 2)⁻¹) • (p - o)
    q ≠ 0 ∧ (((q 0) ^ 2 + (q 1) ^ 2)⁻¹) • q + o = p := by
  intro q
  have hrpos : 0 < (p 0 - o 0) ^ 2 + (p 1 - o 1) ^ 2 := sq_dist_pos hpo
  have hrne : (p 0 - o 0) ^ 2 + (p 1 - o 1) ^ 2 ≠ 0 := hrpos.ne'
  have hq0 : q 0 = (p 0 - o 0) / ((p 0 - o 0) ^ 2 + (p 1 - o 1) ^ 2) := by
    simp [q, div_eq_inv_mul]
  have hq1 : q 1 = (p 1 - o 1) / ((p 0 - o 0) ^ 2 + (p 1 - o 1) ^ 2) := by
    simp [q, div_eq_inv_mul]
  have hqsq : q 0 ^ 2 + q 1 ^ 2 = ((p 0 - o 0) ^ 2 + (p 1 - o 1) ^ 2)⁻¹ := by
    rw [hq0, hq1]
    field_simp [hrne]
  constructor
  · intro hqzero
    have h0 : q 0 ^ 2 + q 1 ^ 2 = 0 := by rw [hqzero]; simp
    rw [hqsq] at h0
    exact (inv_ne_zero hrne) h0
  · rw [hqsq, inv_inv]
    ext i
    fin_cases i
    · change ((p 0 - o 0) ^ 2 + (p 1 - o 1) ^ 2) * q 0 + o 0 = p 0
      rw [hq0]; field_simp [hrne]; ring
    · change ((p 0 - o 0) ^ 2 + (p 1 - o 1) ^ 2) * q 1 + o 1 = p 1
      rw [hq1]; field_simp [hrne]; ring

/-- Under unit-circle inversion about `o`, a point `p ≠ o` lies on the line
`u 0 * (p 0 - o 0) + u 1 * (p 1 - o 1) = 1` if and only if its inverse `q = ι_o(p)`
lies on the origin-passing circle `q 0 ^ 2 + q 1 ^ 2 = u 0 * q 0 + u 1 * q 1`. -/
theorem inversion_line_iff_origin_circle {o p : ℝ²} (hpo : p ≠ o) (u : ℝ²) :
    let q : ℝ² := (((p 0 - o 0) ^ 2 + (p 1 - o 1) ^ 2)⁻¹) • (p - o)
    u 0 * (p 0 - o 0) + u 1 * (p 1 - o 1) = 1 ↔ q 0 ^ 2 + q 1 ^ 2 = u 0 * q 0 + u 1 * q 1 := by
  intro q
  have hrne : (p 0 - o 0) ^ 2 + (p 1 - o 1) ^ 2 ≠ 0 := (sq_dist_pos hpo).ne'
  have hq0 : q 0 = (p 0 - o 0) / ((p 0 - o 0) ^ 2 + (p 1 - o 1) ^ 2) := by
    simp [q, div_eq_inv_mul]
  have hq1 : q 1 = (p 1 - o 1) / ((p 0 - o 0) ^ 2 + (p 1 - o 1) ^ 2) := by
    simp [q, div_eq_inv_mul]
  rw [hq0, hq1]
  constructor
  · intro h
    field_simp [hrne]
    nlinarith
  · intro h
    field_simp [hrne] at h
    have hmul : ((p 0 - o 0) ^ 2 + (p 1 - o 1) ^ 2) *
        (1 - (u 0 * (p 0 - o 0) + u 1 * (p 1 - o 1))) = 0 := by nlinarith
    have hzero := (mul_eq_zero.mp hmul).resolve_left hrne
    linarith

/-- Any linear equation `u 0 * (p 0 - o 0) + u 1 * (p 1 - o 1) = 1` with `u ≠ 0`
cuts out a collinear set in `ℝ²`. -/
lemma shifted_linear_collinear (o u : ℝ²) (hu : u ≠ 0) :
    Collinear ℝ {p : ℝ² | u 0 * (p 0 - o 0) + u 1 * (p 1 - o 1) = 1} := by
  have hune : u 0 ≠ 0 ∨ u 1 ≠ 0 := by
    by_contra h
    push Not at h
    apply hu
    ext i
    fin_cases i <;> [exact h.1; exact h.2]
  rw [collinear_iff_exists_forall_eq_smul_vadd]
  rcases hune with hu0 | hu1
  · refine ⟨o + (1 / u 0) • (EuclideanSpace.single 0 (1 : ℝ) : ℝ²),
      (-u 1 / u 0) • (EuclideanSpace.single 0 (1 : ℝ) : ℝ²) +
      (EuclideanSpace.single 1 (1 : ℝ) : ℝ²), ?_⟩
    intro p hp
    have hp' : u 0 * (p 0 - o 0) + u 1 * (p 1 - o 1) = 1 := hp
    refine ⟨p 1 - o 1, ?_⟩
    ext i
    fin_cases i
    · simp
      field_simp [hu0]
      linarith
    · simp
  · refine ⟨o + (1 / u 1) • (EuclideanSpace.single 1 (1 : ℝ) : ℝ²),
      (EuclideanSpace.single 0 (1 : ℝ) : ℝ²) +
      (-u 0 / u 1) • (EuclideanSpace.single 1 (1 : ℝ) : ℝ²), ?_⟩
    intro p hp
    have hp' : u 0 * (p 0 - o 0) + u 1 * (p 1 - o 1) = 1 := hp
    refine ⟨p 0 - o 0, ?_⟩
    ext i
    fin_cases i
    · simp
    · simp
      field_simp [hu1]
      linarith

/-- Inverting any five-free point set `S` about a center `o ∉ S` yields a set
with at most 4 points on every circle passing through the origin. -/
theorem inversion_origin_circle_five_free {S : Finset ℝ²} {o : ℝ²}
    (hnc : NonCollinearFor 5 (S : Set ℝ²)) (ho : o ∉ S) (u : ℝ²) (hu : u ≠ 0) :
    let ι : ℝ² → ℝ² := fun p => (((p 0 - o 0) ^ 2 + (p 1 - o 1) ^ 2)⁻¹) • (p - o)
    ((S.image ι).filter (fun q => q 0 ^ 2 + q 1 ^ 2 = u 0 * q 0 + u 1 * q 1)).card ≤ 4 := by
  intro ι
  have hinj : Set.InjOn ι (S : Set ℝ²) := by
    intro p1 hp1 p2 hp2 heq
    have hp1ne : p1 ≠ o := fun h => ho (h ▸ hp1)
    have hp2ne : p2 ≠ o := fun h => ho (h ▸ hp2)
    have h1 := (inversion_involutive hp1ne).2
    have h2 := (inversion_involutive hp2ne).2
    change (((ι p1 0) ^ 2 + (ι p1 1) ^ 2)⁻¹) • ι p1 + o = p1 at h1
    change (((ι p2 0) ^ 2 + (ι p2 1) ^ 2)⁻¹) • ι p2 + o = p2 at h2
    rw [← h1, ← h2, heq]
  have himg : (S.filter (fun p => u 0 * (p 0 - o 0) + u 1 * (p 1 - o 1) = 1)).image ι =
      (S.image ι).filter (fun q => q 0 ^ 2 + q 1 ^ 2 = u 0 * q 0 + u 1 * q 1) := by
    ext q
    simp only [Finset.mem_image, Finset.mem_filter]
    constructor
    · rintro ⟨p, ⟨hpS, hpL⟩, rfl⟩
      have hpo : p ≠ o := fun h => ho (h ▸ hpS)
      exact ⟨⟨p, hpS, rfl⟩, (inversion_line_iff_origin_circle hpo u).mp hpL⟩
    · rintro ⟨⟨p, hpS, rfl⟩, hqC⟩
      have hpo : p ≠ o := fun h => ho (h ▸ hpS)
      exact ⟨p, ⟨hpS, (inversion_line_iff_origin_circle hpo u).mpr hqC⟩, rfl⟩
  rw [← himg, Finset.card_image_of_injOn (hinj.mono (Finset.coe_subset.mpr (Finset.filter_subset _ S)))]
  by_contra hgt
  push Not at hgt
  obtain ⟨Z, hZsub, hZ5⟩ := Finset.exists_subset_card_eq
    (by omega : 5 ≤ (S.filter (fun p => u 0 * (p 0 - o 0) + u 1 * (p 1 - o 1) = 1)).card)
  have hZS : (Z : Set ℝ²) ⊆ (S : Set ℝ²) :=
    Finset.coe_subset.mpr (hZsub.trans (Finset.filter_subset _ S))
  have hZcol : Collinear ℝ (Z : Set ℝ²) :=
    (shifted_linear_collinear o u hu).subset (fun p hp => (Finset.mem_filter.mp (hZsub hp)).2)
  exact hnc (Z : Set ℝ²) hZS Z.finite_toSet (by rw [Set.ncard_coe_finset]; exact hZ5) hZcol



-- Integer center, normalization, and injectivity reproduced from PR 48802.
private theorem missing_integer (A : Finset ℝ) :
    ∃ j : ℕ, j ≤ A.card ∧ (j : ℝ) ∉ A := by
  by_contra! h
  have sub : ((range (A.card + 1)).image (fun j : ℕ => (j : ℝ))) ⊆ A := by
    intro r hr
    obtain ⟨j, hj, rfl⟩ := mem_image.mp hr
    exact h j (by simpa only [mem_range, Nat.lt_succ_iff] using hj)
  have count := card_le_card sub
  rw [card_image_of_injective _ Nat.cast_injective, card_range] at count
  omega

private noncomputable def point (a b : ℝ) : ℝ² := !₂[a, b]

private noncomputable def det (o p q : ℝ²) : ℝ :=
  (p 0 - o 0) * (q 1 - o 1) - (q 0 - o 0) * (p 1 - o 1)

/-- A bounded integer center avoids every point and every line through two
distinct configuration points, including when the configuration is empty. -/
theorem integer_center (S : Finset ℝ²) :
    ∃ x y : ℕ, x ≤ S.card ^ 2 ∧ y ≤ S.card ∧
      (∀ p ∈ S, p ≠ (!₂[(x : ℝ), (y : ℝ)] : ℝ²)) ∧
      ∀ p ∈ S, ∀ q ∈ S, p ≠ q →
        (p 0 - x) * (q 1 - y) ≠ (q 0 - x) * (p 1 - y) := by
  obtain ⟨y, hy, hys⟩ := missing_integer (S.image (fun p => p 1))
  have off_y (p : ℝ²) (hp : p ∈ S) : p 1 ≠ (y : ℝ) := by
    intro he
    exact hys (he ▸ mem_image_of_mem (fun p : ℝ² => p 1) hp)
  let cut (v : ℝ² × ℝ²) :=
    v.1 0 + ((y : ℝ) - v.1 1) * (v.2 0 - v.1 0) / (v.2 1 - v.1 1)
  obtain ⟨x, hx, hxs⟩ := missing_integer ((S ×ˢ S).image cut)
  refine ⟨x, y, ?_, hy.trans card_image_le, ?_, ?_⟩
  · simpa [pow_two] using hx.trans (card_image_le (f := cut) (s := S ×ˢ S))
  · intro p hp he
    exact off_y p hp (congrArg (fun v : ℝ² => v 1) he)
  · intro p hp q hq hpq hd
    by_cases hrow : q 1 = p 1
    · have hcol : p 0 ≠ q 0 := by
        intro hh
        apply hpq
        ext i
        fin_cases i
        · exact hh
        · exact hrow.symm
      apply mul_ne_zero (sub_ne_zero.mpr hcol) (sub_ne_zero.mpr (off_y p hp))
      rw [hrow] at hd
      nlinarith only [hd]
    · have hcut : cut (p, q) = (x : ℝ) := by
        dsimp [cut]
        field_simp [sub_ne_zero.mpr hrow]
        nlinarith only [hd]
      exact hxs (hcut ▸ mem_image_of_mem cut (mem_product.mpr ⟨hp, hq⟩))

private abbrev shifted (o u p : ℝ²) : Prop :=
  u 0 * (p 0 - o 0) + u 1 * (p 1 - o 1) = 1

private abbrev circle (u q : ℝ²) : Prop :=
  q 0 ^ 2 + q 1 ^ 2 = u 0 * q 0 + u 1 * q 1

private noncomputable def invert (o p : ℝ²) : ℝ² :=
  (((p 0 - o 0) ^ 2 + (p 1 - o 1) ^ 2)⁻¹) • (p - o)

private theorem normalized {o p q : ℝ²} (hpq : p ≠ q) (hd : det o p q ≠ 0) :
    ∃ u : ℝ², u ≠ 0 ∧ ∀ z : ℝ², z ∈ line[ℝ, p, q] ↔ shifted o u z := by
  let u := point ((q 1 - p 1) / det o p q) ((p 0 - q 0) / det o p q)
  have sp : shifted o u p := by
    change (q 1 - p 1) / det o p q * (p 0 - o 0) +
      (p 0 - q 0) / det o p q * (p 1 - o 1) = 1
    field_simp [hd]
    unfold det
    ring
  have sq : shifted o u q := by
    change (q 1 - p 1) / det o p q * (q 0 - o 0) +
      (p 0 - q 0) / det o p q * (q 1 - o 1) = 1
    field_simp [hd]
    unfold det
    ring
  have hu : u ≠ 0 := by
    intro h
    simp [shifted, h] at sp
  refine ⟨u, hu, fun z => ⟨?_, ?_⟩⟩
  · intro hz
    obtain ⟨t, rfl⟩ := mem_affineSpan_pair_iff_exists_lineMap_eq.mp hz
    simp only [shifted, AffineMap.lineMap_apply_module, PiLp.add_apply, PiLp.smul_apply,
      smul_eq_mul]
    linear_combination (1 - t) * sp + t * sq
  · intro hz
    exact (shifted_linear_collinear o u hu).mem_affineSpan_of_mem_of_ne sp sq hz hpq

private theorem inverse_injective (S : Finset ℝ²) (o : ℝ²)
    (off : ∀ p ∈ S, p ≠ o) : Set.InjOn (invert o) (↑S : Set ℝ²) := by
  intro a ha b hb he
  let recover (q : ℝ²) := ((q 0 ^ 2 + q 1 ^ 2)⁻¹) • q + o
  exact (inversion_involutive (off a ha)).2.symm.trans
    ((congrArg recover he).trans (inversion_involutive (off b hb)).2)


private noncomputable abbrev abcOf (u : ℝ²) : ℝ × ℝ × ℝ := (1,-u 0,-u 1)
private abbrev onC (k : ℝ × ℝ × ℝ) (v : ℝ²) : Prop :=
  k.1 * (v 0 ^ 2 + v 1 ^ 2) + k.2.1 * v 0 + k.2.2 * v 1 = 0

private lemma onC_iff (u v : ℝ²) : onC (abcOf u) v ↔ circle u v := by
  unfold onC abcOf circle
  dsimp
  constructor <;> intro h <;> linarith

private lemma nonzero_coords {u : ℝ²} (h : u ≠ 0) : u 0 ≠ 0 ∨ u 1 ≠ 0 := by
  by_contra! hn
  apply h
  ext i
  fin_cases i <;> simp [hn]

private lemma inv_coords (o p : ℝ²) (i : Fin 2) :
    invert o p i = (p i - o i) / ((p 0 - o 0)^2 + (p 1-o 1)^2) := by
  simp [invert, div_eq_inv_mul]

private lemma radial_cap (S : Finset ℝ²) (o : ℝ²) (off : ∀ p ∈ S, p ≠ o)
    (avoid : ∀ p ∈ S, ∀ q ∈ S, p ≠ q → det o p q ≠ 0) (b c : ℝ) (hbc : b ≠ 0 ∨ c ≠ 0) :
    ((S.image (invert o)).filter fun v => onC (0,b,c) v).card ≤ 1 := by
  apply Finset.card_le_one.mpr
  intro u hu v hv
  obtain ⟨hu,hu'⟩ := mem_filter.mp hu
  obtain ⟨hv,hv'⟩ := mem_filter.mp hv
  obtain ⟨p,hp,rfl⟩ := mem_image.mp hu
  obtain ⟨q,hq,rfl⟩ := mem_image.mp hv
  have lin (z : ℝ²) (hz : z ∈ S) (h : onC (0,b,c) (invert o z)) :
      b * (z 0-o 0) + c * (z 1-o 1) = 0 := by
    simp only [onC, zero_mul, zero_add, inv_coords] at h
    field_simp [(sq_dist_pos (off z hz)).ne'] at h
    linarith
  have P := lin p hp hu'
  have Q := lin q hq hv'
  congr 1
  by_contra ne
  apply avoid p hp q hq ne
  rcases hbc with hb | hc
  · apply (mul_eq_zero.mp (show b * det o p q = 0 by
      unfold det
      linear_combination (q 1-o 1)*P - (p 1-o 1)*Q)).resolve_left hb
  · apply (mul_eq_zero.mp (show c * det o p q = 0 by
      unfold det
      linear_combination (p 0-o 0)*Q - (q 0-o 0)*P)).resolve_left hc

private lemma any_cap (S : Finset ℝ²) (o : ℝ²) (off : ∀ p ∈ S, p ≠ o)
    (avoid : ∀ p ∈ S, ∀ q ∈ S, p ≠ q → det o p q ≠ 0)
    (nc : NonCollinearFor 5 (S : Set ℝ²)) (a b c : ℝ) (hbc : b ≠ 0 ∨ c ≠ 0) :
    ((S.image (invert o)).filter fun v => onC (a,b,c) v).card ≤ 4 := by
  by_cases ha : a = 0
  · subst a
    exact (radial_cap S o off avoid b c hbc).trans (by decide)
  let w : ℝ² := !₂[-b/a,-c/a]
  have ww : w ≠ 0 := by
    intro he
    rcases hbc with hb | hc
    · apply hb
      have h := congrArg (fun z : ℝ² => z 0) he
      change -b/a = 0 at h
      simpa [ha] using h
    · apply hc
      have h := congrArg (fun z : ℝ² => z 1) he
      change -c/a = 0 at h
      simpa [ha] using h
  have he : ((S.image (invert o)).filter fun v => onC (a,b,c) v) =
      ((S.image (invert o)).filter (circle w)) := by
    apply filter_congr
    intro v _
    change (a*(v 0^2+v 1^2)+b*v 0+c*v 1=0) ↔
      v 0^2+v 1^2=(-b/a)*v 0+(-c/a)*v 1
    field_simp [ha]
    constructor <;> intro h <;> linarith
  rw [he]
  exact inversion_origin_circle_five_free nc (fun h => off o h rfl) w ww

private lemma marked (S : Finset ℝ²) (o p : ℝ²) (off : ∀ z ∈ S, z ≠ o)
    (avoid : ∀ x ∈ S, ∀ y ∈ S, x ≠ y → det o x y ≠ 0)
    (hp : p ∈ S) (A : Finset (AffineSubspace ℝ ℝ²))
    (hA : ∀ L ∈ A, p ∈ L ∧ L ∈ linesWithPointsFor 4 (S : Set ℝ²)) :
    ∃ C : Finset (ℝ × ℝ × ℝ), C.card = A.card ∧
      (∀ k ∈ C, k.1 = 1 ∧ (k.2.1 ≠ 0 ∨ k.2.2 ≠ 0) ∧ onC k (invert o p) ∧
        ((S.image (invert o)).filter (onC k)).card = 4) ∧
      ∀ k ∈ C, ∀ l ∈ C, (∀ v ∈ S.image (invert o), onC k v ↔ onC l v) → k = l := by
  have code (L : ↥A) : ∃ u : ℝ², u ≠ 0 ∧ ∀ z : ℝ², z ∈ L.val ↔ shifted o u z := by
    obtain ⟨x,hx,y,hy,hxy,he⟩ := (hA L L.property).2.1
    rw [← he]
    exact normalized hxy (avoid x hx y hy hxy)
  choose label info using code
  let tag (L : ↥A) := abcOf (label L)
  have incid (L : ↥A) (z : ℝ²) (hz : z ∈ S) : onC (tag L) (invert o z) ↔ z ∈ L.val :=
    ((onC_iff _ _).trans (inversion_line_iff_origin_circle (off z hz) _).symm).trans
      ((info L).2 z).symm
  have uniq (L K : ↥A) (he : ∀ z ∈ S, z ∈ L.val ↔ z ∈ K.val) : L = K := by
    apply Subtype.ext
    apply le_antisymm
    · obtain ⟨x,hx,y,hy,hxy,h⟩ := (hA L L.property).2.1
      rw [← h]
      apply affineSpan_le.mpr
      exact Set.insert_subset ((he x hx).mp (h ▸ left_mem_affineSpan_pair _ _ _))
        (Set.singleton_subset_iff.mpr ((he y hy).mp (h ▸ right_mem_affineSpan_pair _ _ _)))
    · obtain ⟨x,hx,y,hy,hxy,h⟩ := (hA K K.property).2.1
      rw [← h]
      apply affineSpan_le.mpr
      exact Set.insert_subset ((he x hx).mpr (h ▸ left_mem_affineSpan_pair _ _ _))
        (Set.singleton_subset_iff.mpr ((he y hy).mpr (h ▸ right_mem_affineSpan_pair _ _ _)))
  have dist (L K : ↥A) (he : ∀ v ∈ S.image (invert o), onC (tag L) v ↔ onC (tag K) v) : L = K :=
    uniq L K (fun z hz => ((incid L z hz).symm.trans (he _ (mem_image_of_mem _ hz))).trans (incid K z hz))
  have inj : Function.Injective tag := fun L K eq => dist L K (by rw [eq]; simp)
  refine ⟨A.attach.image tag, by rw [card_image_of_injective _ inj, card_attach], ?_, ?_⟩
  · intro k hk
    obtain ⟨L,_,rfl⟩ := mem_image.mp hk
    refine ⟨rfl, ?_, (incid L p hp).mpr (hA L L.property).1, ?_⟩
    · simpa [tag, abcOf] using nonzero_coords (info L).1
    rw [filter_image, card_image_of_injOn ((inverse_injective S o off).mono
      (coe_subset.mpr (filter_subset _ S)))]
    have trans : (S.filter fun z => onC (tag L) (invert o z)) = S.filter (fun z => z ∈ L.val) :=
      filter_congr (incid L)
    rw [trans, ← Set.ncard_coe_finset]
    have hset : ((S.filter (fun z => z ∈ L.val) : Finset ℝ²) : Set ℝ²) =
        (L.val : Set ℝ²) ∩ (S : Set ℝ²) := by ext z; simp [and_comm]
    rw [hset]
    exact (hA L L.property).2.2
  · intro k hk l hl he
    obtain ⟨L,_,rfl⟩ := mem_image.mp hk
    obtain ⟨K,_,rfl⟩ := mem_image.mp hl
    exact congrArg tag (dist L K he)

private lemma invert_eq_basis (o p : ℝ²) :
    invert o p =
      let r2 := (p 0-o 0)^2+(p 1-o 1)^2
      ((p 0-o 0)/r2) • (EuclideanSpace.single 0 (1 : ℝ) : ℝ²) +
      ((p 1-o 1)/r2) • (EuclideanSpace.single 1 (1 : ℝ) : ℝ²) := by
  ext i
  fin_cases i <;> simp [inv_coords]

theorem marked_inversion_strong (S T : Finset ℝ²) (sub : T ⊆ S)
    (nc : NonCollinearFor 5 (S : Set ℝ²)) :
    ∃ x y : ℕ, x ≤ S.card^2 ∧ y ≤ S.card ∧
      let o : ℝ² := !₂[(x:ℝ),(y:ℝ)]
      (∀ p ∈ S, p ≠ o) ∧ (S.image (invert o)).card = S.card ∧
      (T.image (invert o)).card = T.card ∧
      (∀ v ∈ S.image (invert o), v 0^2+v 1^2 ≠ 0) ∧
      (∀ a b c : ℝ, (b ≠ 0 ∨ c ≠ 0) →
        ((S.image (invert o)).filter (onC (a,b,c))).card ≤ 4) ∧
      ∀ p ∈ T, ∀ A : Finset (AffineSubspace ℝ ℝ²),
        (∀ L ∈ A, p ∈ L ∧ L ∈ linesWithPointsFor 4 (S : Set ℝ²)) →
        ∃ C : Finset (ℝ × ℝ × ℝ), C.card = A.card ∧
          (∀ k ∈ C, k.1 = 1 ∧ (k.2.1 ≠ 0 ∨ k.2.2 ≠ 0) ∧ onC k (invert o p) ∧
            ((S.image (invert o)).filter (onC k)).card = 4) ∧
          ∀ k ∈ C, ∀ l ∈ C, (∀ v ∈ S.image (invert o), onC k v ↔ onC l v) → k = l := by
  obtain ⟨x,y,hx,hy,off,av⟩ := integer_center S
  let o : ℝ² := !₂[(x:ℝ),(y:ℝ)]
  have avoid : ∀ p ∈ S, ∀ q ∈ S, p ≠ q → det o p q ≠ 0 :=
    fun p hp q hq hne => sub_ne_zero.mpr (av p hp q hq hne)
  refine ⟨x,y,hx,hy,off,card_image_of_injOn (inverse_injective S o off),
    card_image_of_injOn ((inverse_injective S o off).mono (coe_subset.mpr sub)), ?_,
    any_cap S o off avoid nc, fun p hp A hA => marked S o p off avoid (sub hp) A hA⟩
  intro v hv hzero
  obtain ⟨p,hp,rfl⟩ := mem_image.mp hv
  apply (inversion_involutive (off p hp)).1
  change invert o p = 0
  ext i
  fin_cases i
  · change invert o p 0 = 0
    nlinarith [sq_nonneg (invert o p 1)]
  · change invert o p 1 = 0
    nlinarith [sq_nonneg (invert o p 0)]

end OMA.MarkedOriginCircles

open OMA.MarkedOriginCircles EuclideanGeometry Finset
open scoped Classical

theorem OMA.solution : OMA.R_Erdos101_erdos_101_R1_H1_R7.H1 := by
  intro τ _ S T sub nc dense
  obtain ⟨x,y,_,_,off,sc,tc,nz,cap,hs⟩ := marked_inversion_strong S T sub nc
  let o : ℝ² := !₂[(x:ℝ),(y:ℝ)]
  refine ⟨o,off,?_⟩
  simp only [← invert_eq_basis]
  refine ⟨sc,tc,nz,cap,?_⟩
  intro u hu
  obtain ⟨p,hp,rfl⟩ := mem_image.mp hu
  obtain ⟨A,ha,hA⟩ := dense p hp
  obtain ⟨C,cc,hC,_⟩ := hs p hp A hA
  refine ⟨C, ?_, fun k hk => (hC k hk).2⟩
  rw [cc, sc]
  exact ha
