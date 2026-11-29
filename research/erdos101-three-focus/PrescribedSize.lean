import NearLinearDegree

/-!
# Near-linear degree at three canonical foci at every sufficiently large size

Disjoint generic translations preserve the original four-point lines. Place all
copies before adding the three common foci, then pad the ambient set to its
prescribed size. Genbox's formalization of the Solymosi–Stojaković theorem
supplies the original global four-line examples.

A related generic-copy construction appears in Lemma 2 of the paper by
Bernardo Ábrego and Silvia Fernández-Merchant cited in the README.
-/

section

/- The finite rainbow core before duplication, with explicit degree rounding. -/
namespace FocusCopies
open ThreeFocus FocusPlant EuclideanGeometry
open scoped Classical

theorem from_four_lines (S : Finset Plane) (hn : 4 ≤ S.card)
    (nc : NonCollinearFor 5 (S : Set Plane)) (pos : 0 < nfour S) :
    ∃ (A : Core) (d : ℕ), A.V.card ≤ S.card ∧ 4 ≤ A.V.card ∧ A.V.card ≤ 4*A.V2.card ∧
      nfour S < 128*S.card*(d+1) ∧ ∀ w ∈ A.V2, d ≤ deg A.Q w := by
  let d := nfour S/(128*S.card)
  have bound : 128*S.card*d ≤ nfour S := Nat.mul_div_le ..
  have rich : 64*S.card*d < nfour S := by
    by_cases hz : d = 0
    · simpa [hz] using pos
    · have hp : 0 < S.card*d := Nat.mul_pos (by omega) (Nat.pos_of_ne_zero hz)
      rw [Nat.mul_assoc] at bound ⊢; omega
  obtain ⟨U,Z,X,W,T,Q,sub,_,hu,hw,D⟩ := OMA.RainbowCore.finite_core S d hn nc rich
  let A : Core := ⟨U,Z,X,W,T,Q,D.nc,D.sub0,D.sub1,D.sub2,D.sub3,
    D.d01,D.d02,D.d03,D.d12,D.d13,D.d23,D.rows,D.pairs⟩
  refine ⟨A,d,Finset.card_le_card sub,hu,hw,?_,D.degree⟩
  rw [Nat.mul_comm]
  exact (Nat.div_lt_iff_lt_mul (by omega : 0<128*S.card)).mp (Nat.lt_succ_self d)
end FocusCopies

end

section

/- A translation parameter outside all pair lines of S−T separates two finite
plane sets without creating mixed collinear triples. -/
namespace FocusCopies
open ThreeFocus FocusPlant EuclideanGeometry
open scoped Classical
noncomputable section

def shift (t : Plane) : Plane ≃ᵃ[ℝ] Plane := AffineEquiv.vaddConst ℝ t
lemma shift_apply (t x : Plane) : shift t x = x+t := rfl

theorem translate_separate (S T : Finset Plane) :
    ∃ t : Plane, let U := T.image (shift t)
      Disjoint S U ∧
      (∀ a ∈ S, ∀ b ∈ S, a ≠ b → ∀ x ∈ U, x ∉ line[ℝ,a,b]) ∧
      (∀ a ∈ U, ∀ b ∈ U, a ≠ b → ∀ x ∈ S, x ∉ line[ℝ,a,b]) := by
  classical
  let D := (S ×ˢ T).image (fun p : Plane × Plane => p.1-p.2)
  have diff (x) (hx : x ∈ S) (y) (hy : y ∈ T) : x-y ∈ D :=
    Finset.mem_image_of_mem (fun p : Plane × Plane => p.1-p.2) (Finset.mem_product.mpr ⟨hx,hy⟩ : (x,y) ∈ S ×ˢ T)
  obtain ⟨t,td,avoid⟩ := unrestrained D
  refine ⟨t,?_,?_,?_⟩
  · apply Finset.disjoint_left.mpr
    intro x hx hm
    obtain ⟨y,hy,eq⟩ := Finset.mem_image.mp hm
    have tx : x-y=t := by rw [←eq,shift_apply]; abel
    exact td (tx ▸ diff x hx y hy)
  · intro a ha b hb ab x hx onL
    obtain ⟨y,hy,rfl⟩ := Finset.mem_image.mp hx
    obtain ⟨u,he⟩ := mem_affineSpan_pair_iff_exists_lineMap_eq.mp onL
    apply avoid (a-y) (diff _ ha _ hy) (b-y) (diff _ hb _ hy)
      (fun eq => ab (sub_left_inj.mp eq))
    apply mem_affineSpan_pair_iff_exists_lineMap_eq.mpr
    refine ⟨u,?_⟩
    calc
      AffineMap.lineMap (a-y) (b-y) u = AffineMap.lineMap a b u - y := by
        simp only [AffineMap.lineMap_apply_module]; module
      _ = t := by rw [he,shift_apply]; abel
  · intro a ha b hb ab x hx onL
    obtain ⟨y,hy,rfl⟩ := Finset.mem_image.mp ha
    obtain ⟨z,hz,rfl⟩ := Finset.mem_image.mp hb
    obtain ⟨u,he⟩ := mem_affineSpan_pair_iff_exists_lineMap_eq.mp onL
    apply avoid (x-y) (diff _ hx _ hy) (x-z) (diff _ hx _ hz)
      (fun eq => ab (congrArg _ (sub_right_inj.mp eq)))
    apply mem_affineSpan_pair_iff_exists_lineMap_eq.mpr
    refine ⟨u,?_⟩
    rw [←he]
    simp only [shift_apply,AffineMap.lineMap_apply_module]
    module

theorem union_cap {S T : Finset Plane}
    (cs : NonCollinearFor 5 (S : Set Plane)) (ct : NonCollinearFor 5 (T : Set Plane))
    (avoidST : ∀ a ∈ S, ∀ b ∈ S, a ≠ b → ∀ x ∈ T, x ∉ line[ℝ,a,b])
    (avoidTS : ∀ a ∈ T, ∀ b ∈ T, a ≠ b → ∀ x ∈ S, x ∉ line[ℝ,a,b]) :
    ∀ M, proper M → load (S ∪ T) M ≤ 4 := by
  classical
  intro M pm
  have zero {P R : Finset Plane}
      (avoid : ∀ a ∈ P, ∀ b ∈ P, a ≠ b → ∀ x ∈ R, x ∉ line[ℝ,a,b])
      (two : 1 < load P M) : load R M = 0 := by
    obtain ⟨a,ha,b,hb,ab⟩ := Finset.one_lt_card.mp two
    obtain ⟨ap,am⟩ := Finset.mem_filter.mp ha
    obtain ⟨bp,bm⟩ := Finset.mem_filter.mp hb
    obtain ⟨x,y,_,eq⟩ := pm
    have ml : line[ℝ,a,b] = M := (affineSpan_pair_eq_of_mem_of_mem_of_ne (eq ▸ am) (eq ▸ bm) ab).trans eq.symm
    by_contra! hn
    obtain ⟨r,hr⟩ := Finset.card_pos.mp (show 0 < (R.filter (· ∈ M)).card by exact Nat.pos_of_ne_zero hn)
    obtain ⟨rr,rm⟩ := Finset.mem_filter.mp hr
    exact avoid a ap b bp ab r rr (ml.symm ▸ rm)
  have ub : load (S ∪ T) M ≤ load S M + load T M := by
    unfold load; rw [Finset.filter_union]; exact Finset.card_union_le ..
  have bs := nc_load cs M pm
  have bt := nc_load ct M pm
  by_cases hs : 1 < load S M
  · have ht := zero avoidST hs; omega
  · by_cases ht : 1 < load T M
    · have h := zero avoidTS ht; omega
    · omega

end
end FocusCopies

end

section

/- Combining disjointly positioned rainbow systems while preserving both degree functions. -/
namespace FocusCopies
open ThreeFocus FocusPlant EuclideanGeometry
open scoped Classical
noncomputable section

lemma disjParts {X Y : Finset Plane} (sep : Disjoint X Y)
    {A B C D : Finset Plane} (a : A ⊆ X) (b : B ⊆ Y) (c : C ⊆ X) (d : D ⊆ Y)
    (ac : Disjoint A C) (bd : Disjoint B D) : Disjoint (A ∪ B) (C ∪ D) :=
  Finset.disjoint_union_left.mpr ⟨Finset.disjoint_union_right.mpr ⟨ac,sep.mono a d⟩,
    Finset.disjoint_union_right.mpr ⟨sep.symm.mono b c,bd⟩⟩

theorem union_system (A B : Core) (sep : Disjoint A.V B.V)
    (noAB : ∀ a ∈ A.V, ∀ b ∈ A.V, a≠b → ∀ x ∈ B.V, x ∉ line[ℝ,a,b])
    (noBA : ∀ a ∈ B.V, ∀ b ∈ B.V, a≠b → ∀ x ∈ A.V, x ∉ line[ℝ,a,b]) :
    ∃ C : Core, C.V=A.V∪B.V ∧ C.V2=A.V2∪B.V2 ∧ C.Q=A.Q∪B.Q ∧
      (∀ w ∈ A.V2, deg C.Q w = deg A.Q w) ∧ (∀ w ∈ B.V2, deg C.Q w = deg B.Q w) := by
  classical
  let V := A.V ∪ B.V
  let Z := A.V0 ∪ B.V0
  let X := A.V1 ∪ B.V1
  let W := A.V2 ∪ B.V2
  let T := A.V3 ∪ B.V3
  let Q := A.Q ∪ B.Q
  have s0 : Z ⊆ V := Finset.union_subset_union A.s0 B.s0
  have s1 : X ⊆ V := Finset.union_subset_union A.s1 B.s1
  have s2 : W ⊆ V := Finset.union_subset_union A.s2 B.s2
  have s3 : T ⊆ V := Finset.union_subset_union A.s3 B.s3
  have d01 := disjParts sep A.s0 B.s0 A.s1 B.s1 A.d01 B.d01
  have d02 := disjParts sep A.s0 B.s0 A.s2 B.s2 A.d02 B.d02
  have d03 := disjParts sep A.s0 B.s0 A.s3 B.s3 A.d03 B.d03
  have d12 := disjParts sep A.s1 B.s1 A.s2 B.s2 A.d12 B.d12
  have d13 := disjParts sep A.s1 B.s1 A.s3 B.s3 A.d13 B.d13
  have d23 := disjParts sep A.s2 B.s2 A.s3 B.s3 A.d23 B.d23
  have cap := union_cap A.fiveFree B.fiveFree noAB noBA
  have nd {U H : Finset Plane} {x y} (h : Disjoint U H) (hx : x ∈ U) (hy : y ∈ H) :
      x ≠ y := fun eq => Finset.disjoint_left.mp h hx (eq.symm ▸ hy)
  have row' (P : Core) (z : P.V0⊆Z) (x : P.V1⊆X) (w : P.V2⊆W) (t : P.V3⊆T)
      {q} (mem : q∈P.Q) : row V Z X W T q := by
    obtain ⟨h0,h1,h2,h3,_,e2,e3⟩ := P.rows q mem
    have hz := z h0
    have hx := x h1
    have hw := w h2
    have ht := t h3
    have ne := nd d01 hz hx
    exact ⟨hz,hx,hw,ht,four_line (s0 hz) (s1 hx) (s2 hw) (s3 ht) ne (nd d02 hz hw)
      (nd d03 hz ht) (nd d12 hx hw) (nd d13 hx ht) (nd d23 hw ht) e2 e3 (cap _ ⟨_,_,ne,rfl⟩),e2,e3⟩
  have rows (q) (hq : q ∈ Q) : row V Z X W T q := by
    rcases Finset.mem_union.mp hq with h | h
    · exact row' A Finset.subset_union_left Finset.subset_union_left Finset.subset_union_left Finset.subset_union_left h
    · exact row' B Finset.subset_union_right Finset.subset_union_right Finset.subset_union_right Finset.subset_union_right h
  have never (U H : Core) (hd : Disjoint U.V H.V) {q r : Quad} (hq : q∈U.Q) (hr : r∈H.Q) :
      ¬ samePair q r := by
    obtain ⟨z,x,w,t,_⟩ := U.rows q hq
    obtain ⟨z',x',w',t',_⟩ := H.rows r hr
    have n0 := nd hd (U.s0 z) (H.s0 z')
    have n1 := nd hd (U.s1 x) (H.s1 x')
    have n2 := nd hd (U.s2 w) (H.s2 w')
    unfold samePair; tauto
  have pairs (q) (hq : q∈Q) (r) (hr : r∈Q) (h : samePair q r) : q=r := by
    rcases Finset.mem_union.mp hq with hq | hq <;> rcases Finset.mem_union.mp hr with hr | hr
    · exact A.pairInj q hq r hr h
    · exact False.elim (never A B sep hq hr h)
    · exact False.elim (never B A sep.symm hq hr h)
    · exact B.pairInj q hq r hr h
  let C : Core := ⟨V,Z,X,W,T,Q,noncol_of_load cap,s0,s1,s2,s3,d01,d02,d03,d12,d13,d23,rows,pairs⟩
  have empty (U H : Core) (hd : Disjoint U.V H.V) (w : Plane) (hw : w ∈ U.V2) :
      H.Q.filter (fun q => q.2.2.1=w) = ∅ := by
    apply Finset.eq_empty_iff_forall_notMem.mpr
    intro q hq
    obtain ⟨qh,qw⟩ := Finset.mem_filter.mp hq
    exact nd hd (U.s2 hw) (H.s2 (H.rows _ qh).2.2.1) qw.symm
  refine ⟨C,rfl,rfl,rfl,?_,?_⟩
  · intro w hw
    change ((A.Q∪B.Q).filter _).card = _
    rw [Finset.filter_union,empty A B sep w hw,Finset.union_empty]; rfl
  · intro w hw
    change ((A.Q∪B.Q).filter _).card = _
    rw [Finset.filter_union,empty B A sep.symm w hw,Finset.empty_union]; rfl

end
end FocusCopies

end

section

/- Arbitrarily many disjoint translated copies with no mixed collinear triples,
followed by a single common-focus planting and affine normalization. -/
namespace FocusCopies
open FocusPlant ThreeFocus EuclideanGeometry
open scoped Classical
noncomputable section

private def empty : Core := ⟨∅,∅,∅,∅,∅,∅,by
  intro S hs _ hc _
  have he : S = ∅ := Set.subset_empty_iff.mp (by simpa using hs)
  simp [he] at hc,
  by simp, by simp, by simp, by simp,by simp,by simp,by simp,by simp,by simp,by simp,by simp,by simp⟩

theorem copies (A : Core) (L : ℕ) :
    ∃ R : Core, R.V.card=L*A.V.card ∧ R.V2.card=L*A.V2.card ∧ R.Q.card=L*A.Q.card ∧
      ∀ w ∈ R.V2, ∃ x ∈ A.V2, deg R.Q w=deg A.Q x := by
  classical
  induction L with
  | zero => exact ⟨empty,by simp [empty],by simp [empty],by simp [empty],by simp [empty]⟩
  | succ L ih =>
    obtain ⟨B,bv,bw,bq,bdeg⟩ := ih
    obtain ⟨t,sep,avoid1,avoid2⟩ := translate_separate B.V A.V
    let e := shift t
    let D := A.push e
    have dV : D.V.card = A.V.card := Finset.card_image_of_injective _ e.injective
    have dW : D.V2.card = A.V2.card := Finset.card_image_of_injective _ e.injective
    have injq : Function.Injective (pushQ e) := by
      rintro ⟨a,b,c,v⟩ ⟨a',b',c',v'⟩ h
      simpa [pushQ,e.injective.eq_iff] using h
    have dQ : D.Q.card=A.Q.card := Finset.card_image_of_injective _ injq
    obtain ⟨R,rv,rw',rq,deg1,deg2⟩ := union_system B D sep avoid1 avoid2
    have ws : Disjoint B.V2 D.V2 := sep.mono B.s2 D.s2
    have qs : Disjoint B.Q D.Q := by
      apply Finset.disjoint_left.mpr
      intro q hq hq'
      exact Finset.disjoint_left.mp sep (B.s0 (B.rows _ hq).1) (D.s0 (D.rows _ hq').1)
    refine ⟨R,?_,?_,?_,?_⟩
    · rw [rv,Finset.card_union_of_disjoint (show Disjoint B.V D.V from sep),bv,dV,Nat.succ_mul]
    · rw [rw',Finset.card_union_of_disjoint ws,bw,dW,Nat.succ_mul]
    · rw [rq,Finset.card_union_of_disjoint qs,bq,dQ,Nat.succ_mul]
    · intro w hw
      rw [rw'] at hw
      rcases Finset.mem_union.mp hw with hw | hw
      · obtain ⟨x,hx,e⟩ := bdeg w hw
        exact ⟨x,hx,(deg1 w hw).trans e⟩
      · obtain ⟨x,hx,eq⟩ := Finset.mem_image.mp (show w∈A.V2.image e from hw)
        exact ⟨x,hx,(deg2 w hw).trans (eq ▸ degree_push A e x)⟩

theorem planted_copies (A : Core) (L d : ℕ)
    (dense : ∀ w ∈ A.V2, d ≤ deg A.Q w) :
    ∃ C : Canonical, C.V.card=3+L*(A.V.card+6*A.V2.card) ∧
      C.V2.card=L*A.V2.card ∧ C.degree=d := by
  obtain ⟨B,bv,bw,_,degrees⟩ := copies A L
  obtain ⟨P⟩ := augment B
  have deep (w : Plane) (hw : w∈P.R.V2) : d ≤ deg P.R.Q w := by
    obtain ⟨x,hx,eq⟩ := degrees w (P.marked ▸ hw)
    exact ((dense x hx).trans_eq eq.symm).trans (P.degree w)
  obtain ⟨C,vs,ws,ds⟩ := canonicalize P.R P.f P.inj P.in0 P.noncol P.off P.common d deep
  refine ⟨C,?_,ws.trans ((congrArg Finset.card P.marked).trans bw),ds⟩
  rw [vs,P.size,bw,bv]
  ring
end
end FocusCopies

end

section

/- Exact multiplicities of all marked neighborhood degrees under translation replication. -/
namespace FocusCopies
open FocusPlant ThreeFocus EuclideanGeometry
open scoped Classical
noncomputable section

def histogram (C : Core) (j : ℕ) := (C.V2.filter (fun w => deg C.Q w = j)).card

theorem histogram_of_union {A B C : Core} (sep : Disjoint A.V2 B.V2)
    (wu : C.V2 = A.V2 ∪ B.V2) (left : ∀ w ∈ A.V2, deg C.Q w = deg A.Q w)
    (right : ∀ w ∈ B.V2, deg C.Q w = deg B.Q w) (j : ℕ) :
    histogram C j = histogram A j + histogram B j := by
  classical
  unfold histogram
  rw [wu,Finset.filter_union,Finset.card_union_of_disjoint (sep.mono (Finset.filter_subset _ _) (Finset.filter_subset _ _))]
  congr 1
  · exact congrArg Finset.card (Finset.filter_congr (fun w hw => by rw [left w hw]))
  · exact congrArg Finset.card (Finset.filter_congr (fun w hw => by rw [right w hw]))

theorem histogram_push (A : Core) (e : Plane ≃ᵃ[ℝ] Plane) (j : ℕ) :
    histogram (A.push e) j = histogram A j := by
  classical
  change ((A.V2.image e).filter _).card = _
  rw [Finset.filter_image,Finset.card_image_of_injective _ e.injective]
  simp only [degree_push,histogram]

/-- A single replicated system simultaneously realizes the exact degree multiset,
vertex and row counts, and hence all degree moments of the old marked class. -/
theorem copies_histogram (A : Core) (L : ℕ) :
    ∃ R : Core, R.V.card = L*A.V.card ∧ R.V2.card = L*A.V2.card ∧ R.Q.card = L*A.Q.card ∧
      ∀ j, histogram R j = L*histogram A j := by
  classical
  induction L with
  | zero =>
    obtain ⟨R,rv,rw',rq,_⟩ := copies A 0
    refine ⟨R,rv,rw',rq,?_⟩
    have hz : R.V2 = ∅ := Finset.card_eq_zero.mp (by simpa using rw')
    simp [histogram,hz]
  | succ L ih =>
    obtain ⟨B,bv,bw,bq,hist⟩ := ih
    obtain ⟨t,sep,cross1,cross2⟩ := translate_separate B.V A.V
    let e := shift t
    let D := A.push e
    have sd : Disjoint B.V D.V := sep
    have sw : Disjoint B.V2 D.V2 := sd.mono B.s2 D.s2
    have sq : Disjoint B.Q D.Q := by
      refine Finset.disjoint_left.mpr (fun q hq hr => ?_)
      exact Finset.disjoint_left.mp sd (B.s0 (B.rows _ hq).1) (D.s0 (D.rows _ hr).1)
    have iq : Function.Injective (pushQ e) := by
      rintro ⟨a,b,c,d⟩ ⟨a',b',c',d'⟩ h
      simpa [pushQ,e.injective.eq_iff] using h
    obtain ⟨R,rv,rw',rq,dl,dr⟩ := union_system B D sd cross1 cross2
    have dV : D.V.card = A.V.card := Finset.card_image_of_injective _ e.injective
    have dW : D.V2.card = A.V2.card := Finset.card_image_of_injective _ e.injective
    have dQ : D.Q.card = A.Q.card := Finset.card_image_of_injective _ iq
    refine ⟨R,?_,?_,?_,?_⟩
    · rw [rv,Finset.card_union_of_disjoint sd,bv,dV,Nat.succ_mul]
    · rw [rw',Finset.card_union_of_disjoint sw,bw,dW,Nat.succ_mul]
    · rw [rq,Finset.card_union_of_disjoint sq,bq,dQ,Nat.succ_mul]
    · intro j
      rw [histogram_of_union sw rw' dl dr,hist,Nat.succ_mul]
      exact congrArg _ (histogram_push A e j)
end
end FocusCopies

end

section

/- Padding a marked rainbow configuration to any prescribed larger size. -/
namespace FocusPlant
open EuclideanGeometry ThreeFocus
open scoped Classical

private lemma load_is_ncard (S : Finset Plane) (L : Line) :
    load S L = ((L : Set Plane) ∩ S).ncard := by
  change (S.filter (· ∈ L)).card = _
  rw [← Set.ncard_coe_finset]
  congr 1
  ext x
  simp [and_comm]

theorem pad_canonical (C : Canonical) (N : ℕ) (h : C.V.card ≤ N) :
    ∃ D : Canonical, D.V.card = N ∧ C.V ⊆ D.V ∧
      D.V0 = C.V0 ∧ D.V1 = C.V1 ∧ D.V2 = C.V2 ∧ D.V3 = C.V3 ∧
      D.Q = C.Q ∧ D.degree = C.degree := by
  obtain ⟨F,sz,dis,bound⟩ := free_foci C.V (N-C.V.card)
  let V := C.V ∪ F
  have sub : C.V ⊆ V := Finset.subset_union_left
  have card : V.card = N := by
    change (C.V ∪ F).card = N
    rw [Finset.card_union_of_disjoint dis.symm,sz]
    omega
  have cap (L) (pr : proper L) : load V L ≤ 4 :=
    (bound L pr).trans (max_le (by decide) (nc_load C.fiveFree L pr))
  have keep {L : Line} (hl : L ∈ linesWithPointsFor 4 (C.V : Set Plane)) :
      L ∈ linesWithPointsFor 4 (V : Set Plane) := by
    obtain ⟨⟨a,ha,b,hb,hab,eq⟩,old⟩ := hl
    refine ⟨⟨a,sub ha,b,sub hb,hab,eq⟩,?_⟩
    have oldcount : load C.V L = 4 := by rw [load_is_ncard]; exact old
    rw [← load_is_ncard]
    exact le_antisymm (cap L ⟨a,b,hab,eq.symm⟩) (oldcount ▸ mono_load sub L)
  let D : Canonical :=
    { C with
      V := V
      fiveFree := noncol_of_load cap
      s0 := C.s0.trans sub
      s1 := C.s1.trans sub
      s2 := C.s2.trans sub
      s3 := C.s3.trans sub
      rows := fun q hq => by
        obtain ⟨h0,h1,h2,h3,hl,hu,hv⟩ := C.rows q hq
        exact ⟨h0,h1,h2,h3,keep hl,hu,hv⟩ }
  exact ⟨D,card,sub,rfl,rfl,rfl,rfl,rfl,rfl⟩

end FocusPlant

end

section

/- Size and degree estimates for a prescribed final cardinality N, using
source size floor(N/K) and whole translated cores followed by neutral padding. -/
namespace FocusExact
open Filter Real FocusRate

theorem pack_numbers (N m w : ℕ) (hm : 0 < m) (mw : m ≤ 4*w) (h : 3 ≤ N) :
    let b := m+6*w
    let L := (N-3)/b
    3+L*b ≤ N ∧ N < 3 + 10*(L*w) + b := by
  intro b L
  have hb : 0 < b := by dsimp [b]; omega
  have divided := Nat.div_add_mod (N-3) b
  have rem := Nat.mod_lt (N-3) hb
  have space : L*b ≤ N-3 := Nat.div_mul_le_self _ _
  have lower : N-3 < L*b+b := by
    have heq : L*b + (N-3)%b = N-3 := by simpa [L,Nat.mul_comm] using divided
    omega
  have bound := Nat.mul_le_mul_left L (show b ≤ 10*w by dsimp [b]; omega)
  have bound' : L*b ≤ 10*(L*w) := by convert bound using 1; ring
  omega

theorem source_fraction {N K : ℕ} (hK : 0 < K) (hN : 2*K ≤ N) :
    K*(N/K) ≤ N ∧ N ≤ 2*K*(N/K) ∧ 1 ≤ N/K := by
  have one : 1 ≤ N/K := (Nat.le_div_iff_mul_le hK).mpr (by simpa using (show K ≤ N by omega))
  have prod := Nat.mul_le_mul_left K one
  have decomp := Nat.div_add_mod N K
  have rem := Nat.mod_lt N hK
  refine ⟨Nat.mul_div_le _ _,?_,one⟩
  nlinarith

theorem degree_transfer {C : ℝ} (hc : 0 ≤ C) (N K d : ℕ) (hK : 0 < K)
    (hN : 2*K ≤ N) (hsource : rate C (N/K : ℕ) ≤ 256*(d:ℝ)) :
    rate C N / (512*(K:ℝ)) ≤ d := by
  obtain ⟨_,hi,hn⟩ := source_fraction hK hN
  have hlog : log ((N/K:ℕ):ℝ) ≤ log (N:ℝ) :=
    log_le_log (by exact_mod_cast (show 0 < N/K by omega)) (by exact_mod_cast Nat.div_le_self N K)
  have decay := exp_le_exp.mpr (mul_le_mul_of_nonpos_left (Real.sqrt_le_sqrt hlog) (neg_nonpos.mpr hc))
  have hsize : (N:ℝ) ≤ 2*(K:ℝ)*((N/K:ℕ):ℝ) := by exact_mod_cast hi
  have main : rate C N ≤ 2*(K:ℝ)*rate C (N/K : ℕ) := calc
    _ ≤ (2*(K:ℝ)*((N/K:ℕ):ℝ))*exp (-C*sqrt (log ((N/K:ℕ):ℝ))) :=
      mul_le_mul hsize decay (exp_nonneg _) (by positivity)
    _ = _ := by unfold rate; ring
  have both := main.trans (mul_le_mul_of_nonneg_left hsource (by positivity : 0 ≤ 2*(K:ℝ)))
  apply (div_le_iff₀ (by positivity)).mpr
  nlinarith only [both]

noncomputable def divisor (N : ℕ) : ℕ := ⌊sqrt (log (N:ℝ))⌋₊ + 1

theorem divisor_pos (N : ℕ) : 0 < divisor N := Nat.zero_lt_succ _

theorem divisor_large : Tendsto divisor atTop atTop := by
  have hs : Tendsto (fun n : ℕ => sqrt (log (n:ℝ))) atTop atTop :=
    sqrt_log_large.comp tendsto_natCast_atTop_atTop
  apply tendsto_atTop.mpr
  intro k
  filter_upwards [hs.eventually_ge_atTop (k:ℝ)] with n hn
  exact (Nat.le_floor hn).trans (Nat.le_succ _)

theorem divisor_upper (N : ℕ) : (divisor N:ℝ) ≤ sqrt (log (N:ℝ)) + 1 := by
  unfold divisor
  push_cast
  linarith [Nat.floor_le (Real.sqrt_nonneg (log (N:ℝ)))]

/-- For each fixed k, the quotient sources grow. The same holds for our variable divisor. -/
theorem source_large : Tendsto (fun N => N/divisor N) atTop atTop := by
  apply tendsto_atTop.mpr
  intro k
  have tend : Tendsto (fun N : ℕ => sqrt (N:ℝ)) atTop atTop := tendsto_sqrt_atTop.comp tendsto_natCast_atTop_atTop
  filter_upwards [tend.eventually_ge_atTop ((k:ℝ)+1),eventually_ge_atTop (1:ℕ)] with N hN h1
  apply (Nat.le_div_iff_mul_le (divisor_pos N)).mpr
  have logN : log (N:ℝ) ≤ N := (log_le_sub_one_of_pos (by exact_mod_cast h1)).trans (by linarith)
  have divBound := (divisor_upper N).trans (show sqrt (log N)+1 ≤ sqrt N+1 by linarith [Real.sqrt_le_sqrt logN])
  have bound := mul_le_mul_of_nonneg_left divBound (Nat.cast_nonneg k)
  have square := Real.sq_sqrt (Nat.cast_nonneg N : (0:ℝ) ≤ N)
  have final : (k:ℝ)*(divisor N:ℝ) ≤ N := by
    nlinarith [mul_nonneg (show 0 ≤ sqrt (N:ℝ) - ((k:ℝ)+1) by linarith) (Real.sqrt_nonneg (N:ℝ))]
  exact_mod_cast final

/-- The extra factor sqrt(log N)+1 costs arbitrarily little in the exponent. -/
theorem slack (C ε : ℝ) (hε : 0 < ε) :
    ∀ᶠ N : ℕ in atTop, rate (C+ε) N ≤ rate C N / (512*(divisor N:ℝ)) := by
  let t (N : ℕ) := sqrt (log (N:ℝ))
  have ts : Tendsto t atTop atTop := sqrt_log_large.comp tendsto_natCast_atTop_atTop
  have pe : 0 < ε^2 := sq_pos_of_pos hε
  filter_upwards [ts.eventually_ge_atTop (2048/ε^2),ts.eventually_ge_atTop 1,
    eventually_ge_atTop (1:ℕ)] with N big positive one
  have linear : 2048 ≤ t N * ε^2 := (div_le_iff₀ pe).mp big
  have quadratic : 2048 * t N ≤ (ε*t N)^2 := by
    nlinarith only [mul_le_mul_of_nonneg_right linear (show 0 ≤ t N by linarith)]
  have expBound : (ε*t N)^2/2 ≤ exp (ε*t N) := by
    have h := Real.pow_div_factorial_le_exp (ε*t N) (by positivity : 0 ≤ ε*t N) 2
    norm_num at h
    linarith
  have Kb : (divisor N:ℝ) ≤ t N+1 := divisor_upper N
  have bound : 512*(divisor N:ℝ) ≤ exp (ε*t N) := by linarith
  apply (le_div_iff₀ (by positivity [divisor_pos N])).mpr
  have xp : 0 < (N:ℝ) := by exact_mod_cast one
  calc
    _ ≤ rate (C+ε) N * exp (ε*t N) :=
      mul_le_mul_of_nonneg_left bound (mul_nonneg xp.le (exp_nonneg _))
    _ = rate C N := by
      rw [as_exp xp,as_exp xp,←exp_add]
      congr 1
      unfold t
      ring

end FocusExact

end

section

/- Pack and pad translated rainbow cores at prescribed N. K is free, allowing
a fixed density/fixed prefactor trade-off as well as a slowly varying K. -/
namespace FocusExact
open Filter Real FocusRate FocusPlant ThreeFocus EuclideanGeometry
open scoped Classical

def CopyInput : Prop := ∀ (A : Core) (L d : ℕ), (∀ w ∈ A.V2, d ≤ deg A.Q w) →
    ∃ R : Canonical, R.V.card = 3+L*(A.V.card+6*A.V2.card) ∧ R.V2.card=L*A.V2.card ∧ R.degree=d

theorem rich_core (C : ℝ) (source : GlobalInput C) :
    ∀ᶠ n : ℕ in atTop, ∃ (A : Core) (d : ℕ), A.V.card ≤ n ∧ 4 ≤ A.V.card ∧
      A.V.card ≤ 4*A.V2.card ∧ rate C n ≤ 256*(d:ℝ) ∧ ∀ w ∈ A.V2, d ≤ deg A.Q w := by
  have large := ((rate_large C).comp tendsto_natCast_atTop_atTop).eventually_ge_atTop 256
  filter_upwards [source,large,eventually_ge_atTop (4:ℕ)] with n hs hr h4
  obtain ⟨S,sz,nc,hline⟩ := hs
  have np : 0 < (n:ℝ) := by exact_mod_cast (show 0<n by omega)
  have count : (n:ℝ)*rate C n ≤ nfour S := by simpa [rate,pow_two,mul_assoc] using hline
  have pos : 0 < nfour S := by
    have : (0:ℝ) < nfour S := lt_of_lt_of_le (mul_pos np (mul_pos np (exp_pos _))) count
    exact_mod_cast this
  obtain ⟨A,d,an,am,aw,rounding,dense⟩ := FocusCopies.from_four_lines S (by omega) nc pos
  rw [sz] at an rounding
  have ru : (nfour S:ℝ) < 128*(n:ℝ)*((d:ℝ)+1) := by exact_mod_cast rounding
  have lower : rate C n < 128*((d:ℝ)+1) := by
    apply (mul_lt_mul_iff_right₀ np).mp
    nlinarith only [count.trans_lt ru]
  change 256 ≤ rate C n at hr
  exact ⟨A,d,an,am,aw,by linarith,dense⟩

theorem pack_at (copy : CopyInput) (C : ℝ) (hc : 0 ≤ C) (N K : ℕ) (kpos : 0<K)
    (N3 : 3 ≤ N) (N2 : 2*K ≤ N) (A : Core) (d : ℕ) (an : A.V.card ≤ N/K) (a4 : 4 ≤ A.V.card)
    (aw : A.V.card ≤ 4*A.V2.card) (src : rate C (N/K : ℕ) ≤ 256*(d:ℝ))
    (dense : ∀ w ∈ A.V2, d ≤ deg A.Q w) :
    ∃ D : Canonical, D.V.card=N ∧ N < 3+10*D.V2.card+7*(N/K) ∧
      rate C N/(512*(K:ℝ)) ≤ D.degree := by
  let b := A.V.card+6*A.V2.card
  let L := (N-3)/b
  obtain ⟨fit,rem⟩ := pack_numbers N A.V.card A.V2.card (by omega) aw N3
  obtain ⟨R,sz,marked,degree⟩ := copy A L d dense
  obtain ⟨D,dsz,_,_,_,dm,_,_,dd⟩ := pad_canonical R N (sz ▸ fit)
  have wle := Finset.card_le_card A.s2
  have wm : D.V2.card = L*A.V2.card := (congrArg Finset.card dm).trans marked
  refine ⟨D,dsz,?_,?_⟩
  · rw [wm]
    change N < 3+10*(L*A.V2.card)+b at rem
    have bb : b ≤ 7*(N/K) := by dsimp [b]; omega
    omega
  · rw [dd,degree]
    exact degree_transfer hc N K d kpos N2 src

theorem exact_family (copy : CopyInput) (C : ℝ) (hc : 0 ≤ C) (source : GlobalInput C)
    (K : ℕ → ℕ) (hk : ∀ N, 0 < K N) (hsource : Tendsto (fun N => N/K N) atTop atTop) :
    ∀ᶠ N : ℕ in atTop, ∃ D : Canonical, D.V.card=N ∧ N < 3+10*D.V2.card+7*(N/K N) ∧
      rate C N/(512*(K N:ℝ)) ≤ D.degree := by
  filter_upwards [hsource.eventually (rich_core C source),hsource.eventually_ge_atTop 2,
    eventually_ge_atTop (3:ℕ)] with N ex two three
  obtain ⟨A,d,an,a4,aw,src,dense⟩ := ex
  exact pack_at copy C hc N _ (hk _) three ((Nat.le_div_iff_mul_le (hk _)).mp two) A d an a4 aw src dense

theorem density_of_remainder {c : ℝ} {N K w : ℕ} (hc : c < 1/10)
    (smallK : 14 ≤ (1-10*c)*(K:ℝ)) (largeN : 6 ≤ (1-10*c)*(N:ℝ))
    (rem : N < 3+10*w+7*(N/K)) : c*(N:ℝ) ≤ w := by
  let η := 1-10*c
  have pos : 0 ≤ η := by dsimp [η]; linarith
  have a : (K:ℝ)*((N/K:ℕ):ℝ) ≤ N := by exact_mod_cast Nat.mul_div_le N K
  have b := mul_le_mul_of_nonneg_right smallK (Nat.cast_nonneg (N/K) : (0:ℝ) ≤ ((N/K:ℕ):ℝ))
  have t := mul_le_mul_of_nonneg_left a pos
  have r : (N:ℝ) < 3+10*(w:ℝ)+7*((N/K:ℕ):ℝ) := by exact_mod_cast rem
  dsimp [η] at t
  nlinarith

end FocusExact

end

section

/- Positive-density canonical configurations at every sufficiently large
prescribed size, with the global stretched-exponential degree scale. -/
namespace FocusExact
open Filter Real FocusPlant FocusRate
open scoped Classical

theorem fixed_density (C : ℝ) (hc : 0 ≤ C) (source : GlobalInput C) (c : ℝ) (h : c < 1/10) :
    ∃ K : ℕ, 0 < K ∧ ∀ᶠ N : ℕ in atTop, ∃ D : Canonical, D.V.card=N ∧
      c*(N:ℝ) ≤ D.V2.card ∧ ∀ w ∈ D.V2, rate C N/(512*(K:ℝ)) ≤ deg D.Q w := by
  have pos : 0 < 1-10*c := by linarith
  obtain ⟨K,hK⟩ := exists_nat_gt (14/(1-10*c))
  have kp : 0 < K := by
    exact_mod_cast lt_trans (by positivity : 0 < 14/(1-10*c)) hK
  have large : Tendsto (fun N : ℕ => N/K) atTop atTop := by
    apply tendsto_atTop.mpr
    intro t
    exact (eventually_ge_atTop (t*K)).mono fun N hn => (Nat.le_div_iff_mul_le kp).mpr hn
  have h14 : 14 ≤ (1-10*c)*(K:ℝ) := by
    have := (div_lt_iff₀ pos).mp hK
    linarith
  refine ⟨K,kp,?_⟩
  filter_upwards [exact_family FocusCopies.planted_copies C hc source (fun _ => K) (fun _ => kp) large,
    (tendsto_natCast_atTop_atTop (R := ℝ)).eventually_ge_atTop (6/(1-10*c))] with N ex six
  obtain ⟨D,sz,rem,pw⟩ := ex
  have h6 := (div_le_iff₀ pos).mp six
  refine ⟨D,sz,density_of_remainder h h14 (by linarith) rem,fun w hw => ?_⟩
  exact pw.trans (by exact_mod_cast D.degree_le w hw)

def ExactSizeRate (C : ℝ) : Prop := ∃ s : ℕ → Canonical,
    (∀ᶠ N : ℕ in atTop, (s N).V.card=N ∧ N < 3+10*(s N).V2.card+7*(N/divisor N) ∧
      ∀ w ∈ (s N).V2, rate C N/(512*(divisor N:ℝ)) ≤ deg (s N).Q w) ∧
    (∀ c : ℝ, c < 1/10 → ∀ᶠ N : ℕ in atTop, c*(N:ℝ) ≤ (s N).V2.card) ∧
    ∀ ε : ℝ, 0 < ε → ∀ᶠ N : ℕ in atTop, ∀ w ∈ (s N).V2,
      rate (C+ε) N ≤ deg (s N).Q w

theorem exact_size_from_input (C : ℝ) (hc : 0 ≤ C) (source : GlobalInput C) : ExactSizeRate C := by
  classical
  let P (N : ℕ) (D : Canonical) : Prop :=
    D.V.card=N ∧ N < 3+10*D.V2.card+7*(N/divisor N) ∧ rate C N/(512*(divisor N:ℝ)) ≤ D.degree
  have ex : ∀ᶠ N in atTop, ∃ D, P N D :=
    exact_family FocusCopies.planted_copies C hc source divisor divisor_pos source_large
  obtain ⟨_,x0,_⟩ := ex.exists
  let s (N : ℕ) : Canonical := if found : ∃ D, P N D then found.choose else x0
  have good : ∀ᶠ N in atTop, P N (s N) := ex.mono fun N found => by
    simpa [s,found] using found.choose_spec
  refine ⟨s,?_,?_,?_⟩
  · filter_upwards [good] with N g
    exact ⟨g.1,g.2.1,fun w hw => g.2.2.trans (by exact_mod_cast (s N).degree_le w hw)⟩
  · intro c h
    have pos : 0 < 1-10*c := by linarith
    have kt : Tendsto (fun N => (divisor N:ℝ)) atTop atTop := tendsto_natCast_atTop_atTop.comp divisor_large
    filter_upwards [good,kt.eventually_ge_atTop (14/(1-10*c)),
      (tendsto_natCast_atTop_atTop (R := ℝ)).eventually_ge_atTop (6/(1-10*c))] with N g k n
    apply density_of_remainder h _ _ g.2.1
    · have := (div_le_iff₀ pos).mp k
      linarith
    · have := (div_le_iff₀ pos).mp n
      linarith
  · intro ε he
    filter_upwards [good,slack C ε he] with N g sl
    exact fun w hw => (sl.trans g.2.2).trans (by exact_mod_cast (s N).degree_le w hw)

theorem all_prescribed_sizes : ∃ C : ℝ, 0 < C ∧ ExactSizeRate C ∧
    ∀ c : ℝ, c < 1/10 → ∃ K : ℕ, 0 < K ∧ ∀ᶠ N : ℕ in atTop,
      ∃ D : Canonical, D.V.card=N ∧ c*(N:ℝ) ≤ D.V2.card ∧
        ∀ w ∈ D.V2, rate C N/(512*(K:ℝ)) ≤ deg D.Q w := by
  obtain ⟨C,hc,source⟩ := OMA.SharpInput.four_line_witnesses
  exact ⟨C,hc,exact_size_from_input C hc.le source,fixed_density C hc.le source⟩

end FocusExact

end

section

/- A concrete constant for density 1/11 at every sufficiently large size. -/
namespace FocusExact
open Filter FocusRate FocusPlant

theorem one_eleventh_of_input (C : ℝ) (hc : 0 ≤ C) (source : GlobalInput C) :
    ∀ᶠ N : ℕ in atTop, ∃ D : Canonical, D.V.card = N ∧ N ≤ 11*D.V2.card ∧
      ∀ w ∈ D.V2, rate C N / 39936 ≤ deg D.Q w := by
  have grow : Tendsto (fun N : ℕ => N/78) atTop atTop := by
    apply tendsto_atTop.mpr
    intro t
    exact (eventually_ge_atTop (t*78)).mono fun N hn =>
      (Nat.le_div_iff_mul_le (by decide : 0<78)).mpr hn
  filter_upwards [exact_family FocusCopies.planted_copies C hc source (fun _ => 78)
    (fun _ => by decide) grow,eventually_ge_atTop (2574:ℕ)] with N ex large
  obtain ⟨D,sz,rem,lower⟩ := ex
  have quota := Nat.mul_div_le N 78
  refine ⟨D,sz,by omega,fun w hw => ?_⟩
  have h := lower.trans (by exact_mod_cast D.degree_le w hw : (D.degree:ℝ) ≤ deg D.Q w)
  norm_num at h ⊢
  exact h

theorem all_sizes_one_eleventh : ∃ C : ℝ, 0 < C ∧ ∀ᶠ N : ℕ in atTop,
    ∃ D : Canonical, D.V.card = N ∧ N ≤ 11*D.V2.card ∧
      ∀ w ∈ D.V2, rate C N / 39936 ≤ deg D.Q w := by
  obtain ⟨C,hc,source⟩ := OMA.SharpInput.four_line_witnesses
  exact ⟨C,hc,one_eleventh_of_input C hc.le source⟩

end FocusExact

end

#print axioms FocusCopies.copies_histogram
#print axioms FocusExact.all_prescribed_sizes
#print axioms FocusExact.all_sizes_one_eleventh
