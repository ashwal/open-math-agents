import Mathlib
import ThreeFocusRefutation
import Inputs.Spheres
import Inputs.Rainbow

/-!
# Common neighbors of three canonical foci with growing degree

The main theorems are `FocusPlant.canonical_growing_degrees` and
`FocusPlant.not_powerSparsity`. They use the global four-line lower examples
of Solymosi and Stojaković as formalized by Jwolf52, that contributor's rainbow
coloring and pruning, and the quadruple encoding in upstream PR 46154.
Pointers to the pinned source and reproduction commands are in the README.
-/

section

/- Reusable finite rainbow incidence system for the three-focus construction. -/
namespace FocusPlant
open ThreeFocus EuclideanGeometry
open scoped Classical
abbrev Quad := Plane × Plane × Plane × Plane

def row (V V0 V1 V2 V3 : Finset Plane) (q : Quad) : Prop :=
  q.1 ∈ V0 ∧ q.2.1 ∈ V1 ∧ q.2.2.1 ∈ V2 ∧ q.2.2.2 ∈ V3 ∧
  line[ℝ,q.1,q.2.1] ∈ linesWithPointsFor 4 (V : Set Plane) ∧
  q.2.2.1 ∈ line[ℝ,q.1,q.2.1] ∧ q.2.2.2 ∈ line[ℝ,q.1,q.2.1]

def samePair (q r : Quad) : Prop :=
  (q.1 = r.1 ∧ q.2.1 = r.2.1) ∨ (q.1 = r.1 ∧ q.2.2.1 = r.2.2.1) ∨
  (q.1 = r.1 ∧ q.2.2.2 = r.2.2.2) ∨ (q.2.1 = r.2.1 ∧ q.2.2.1 = r.2.2.1) ∨
  (q.2.1 = r.2.1 ∧ q.2.2.2 = r.2.2.2) ∨ (q.2.2.1 = r.2.2.1 ∧ q.2.2.2 = r.2.2.2)

structure Core where
  V : Finset Plane
  V0 : Finset Plane
  V1 : Finset Plane
  V2 : Finset Plane
  V3 : Finset Plane
  Q : Finset Quad
  fiveFree : NonCollinearFor 5 (V : Set Plane)
  s0 : V0 ⊆ V
  s1 : V1 ⊆ V
  s2 : V2 ⊆ V
  s3 : V3 ⊆ V
  d01 : Disjoint V0 V1
  d02 : Disjoint V0 V2
  d03 : Disjoint V0 V3
  d12 : Disjoint V1 V2
  d13 : Disjoint V1 V3
  d23 : Disjoint V2 V3
  rows : ∀ q ∈ Q, row V V0 V1 V2 V3 q
  pairInj : ∀ q ∈ Q, ∀ r ∈ Q, samePair q r → q = r

end FocusPlant

end

section

/- Adding fresh foci and private satellites to an existing geometric incidence configuration. -/
namespace FocusPlant
open ThreeFocus EuclideanGeometry
open scoped Classical
noncomputable section

lemma unrestrained (S : Finset Plane) :
    ∃ p ∉ S, ∀ a ∈ S, ∀ b ∈ S, a ≠ b → p ∉ line[ℝ,a,b] := by
  classical
  let T := S.image (fun q : Plane => q 0)
  obtain ⟨t,ht⟩ := Set.infinite_univ.exists_notMem_finset T
  let u : Plane := WithLp.toLp 2 ![t,0]
  let v : Plane := WithLp.toLp 2 ![t,1]
  have huv : u ≠ v := by
    intro h
    have hh := congrArg (fun x : Plane => x 1) h
    change (0:ℝ) = 1 at hh
    norm_num at hh
  have properL : proper (line[ℝ,u,v]) := ⟨u,v,huv,rfl⟩
  obtain ⟨p,_,pn,avoid⟩ := fresh S properL
  refine ⟨p,pn,?_⟩
  intro a ha b hb hab hp
  have eq := avoid a ha b hb hab hp
  have haL : a ∈ line[ℝ,u,v] := eq ▸ left_mem_affineSpan_pair ℝ a b
  obtain ⟨s,hs⟩ := mem_affineSpan_pair_iff_exists_lineMap_eq.mp haL
  have hx := congrArg (fun x : Plane => x 0) hs
  simp [AffineMap.lineMap_apply_module,u,v,PiLp.add_apply,PiLp.smul_apply] at hx
  have xeq : a 0 = t := by linarith
  exact ht.2 (xeq ▸ Finset.mem_image_of_mem _ ha)

lemma insert_free_bound (S : Finset Plane) {p : Plane}
    (avoid : ∀ a ∈ S, ∀ b ∈ S, a ≠ b → p ∉ line[ℝ,a,b]) {M : Line} (hM : proper M) :
    load (insert p S) M ≤ max 2 (load S M) := by
  classical
  by_cases hp : p ∈ M
  · have hs : load S M ≤ 1 := by
      by_contra! h
      obtain ⟨a,ha,b,hb,hab⟩ := Finset.one_lt_card.mp h
      obtain ⟨as_,am⟩ := Finset.mem_filter.mp ha
      obtain ⟨bs,bm⟩ := Finset.mem_filter.mp hb
      obtain ⟨x,y,_,rfl⟩ := hM
      exact avoid a as_ b bs hab ((affineSpan_pair_eq_of_mem_of_mem_of_ne am bm hab).symm ▸ hp)
    unfold load at *
    rw [Finset.filter_insert,if_pos hp]
    exact (Finset.card_insert_le _ _).trans (by omega)
  · simp [load,Finset.filter_insert,hp]

theorem free_foci (S : Finset Plane) (k : ℕ) :
    ∃ F : Finset Plane, F.card = k ∧ Disjoint F S ∧ ∀ M, proper M →
      load (S ∪ F) M ≤ max 2 (load S M) := by
  classical
  induction k with
  | zero => exact ⟨∅,by simp,by simp,by simp⟩
  | succ k ih =>
    obtain ⟨F,hk,hd,condition⟩ := ih
    obtain ⟨p,pn,avoid⟩ := unrestrained (S ∪ F)
    have fp : p ∉ F := fun h => pn (Finset.mem_union_right _ h)
    have sp : p ∉ S := fun h => pn (Finset.mem_union_left _ h)
    refine ⟨insert p F,by simp [fp,hk],?_,?_⟩
    · exact Finset.disjoint_insert_left.mpr ⟨sp,hd⟩
    · intro M hM
      simpa [Finset.union_insert] using (insert_free_bound _ avoid hM).trans
        (max_le (le_max_left _ _) (condition M hM))

theorem pack_over {I : Type*} (base : Finset Plane) (L : I → Line) (J : Finset I)
    (quota : Line → ℕ) (q2 : ∀ M, 2 ≤ quota M) (hb : ∀ M, proper M → load base M ≤ quota M) (properL : ∀ i, proper (L i)) :
    ∃ f : I → Plane, Set.InjOn f (J : Set I) ∧
      (∀ i ∈ J, f i ∈ L i ∧ f i ∉ base) ∧
      ∀ M, proper M → load (base ∪ J.image f) M ≤ quota M + (J.filter (fun i => L i = M)).card := by
  classical
  induction J using Finset.induction_on with
  | empty => exact ⟨fun _ => 0,by simp,by simp,by simpa using hb⟩
  | @insert i J hi ih =>
    obtain ⟨f,hinj,hf,bound⟩ := ih
    let S := base ∪ J.image f
    obtain ⟨p,hp,hn,avoid⟩ := fresh S (properL i)
    let g := Function.update f i p
    have old (j : I) (hj : j ∈ J) : g j = f j := Function.update_of_ne (show j ≠ i by rintro rfl; exact hi hj) _ _
    have neweq : g i = p := Function.update_self ..
    have pbase : p ∉ base := fun h => hn (Finset.mem_union_left _ h)
    have private_ (j) (hj : j ∈ J) : f j ≠ p := fun h => hn (Finset.mem_union_right _ (h ▸ Finset.mem_image_of_mem f hj))
    have imageeq : (insert i J).image g = insert p (J.image f) := by
      rw [Finset.image_insert, neweq, Finset.image_congr (g:=f) (fun j hj => old j hj)]
    refine ⟨g,?_,?_,?_⟩
    · intro a ha b hb hab
      by_cases h : a = i
      · by_cases h' : b = i
        · exact h.trans h'.symm
        · have hb' := (Finset.mem_insert.mp hb).resolve_left h'
          exact False.elim (private_ _ hb' (by simpa [h,neweq,old _ hb'] using hab.symm))
      · have ha' := (Finset.mem_insert.mp ha).resolve_left h
        by_cases h' : b = i
        · exact False.elim (private_ _ ha' (by simpa [h',neweq,old _ ha'] using hab))
        · have hb' := (Finset.mem_insert.mp hb).resolve_left h'
          exact hinj ha' hb' (by simpa [old _ ha',old _ hb'] using hab)
    · intro j hj
      rcases Finset.mem_insert.mp hj with rfl | hj
      · exact neweq.symm ▸ ⟨hp,pbase⟩
      · rw [old _ hj]; exact hf j hj
    · intro M hM
      rw [imageeq,Finset.union_insert]
      change load (insert p S) M ≤ _
      by_cases h : L i = M
      · subst M
        specialize bound (L i) hM
        change load S (L i) ≤ _ at bound
        unfold load at bound ⊢
        rw [Finset.filter_insert,if_pos hp]
        have hi' : i ∉ J.filter (fun j => L j = L i) := by simp [hi]
        rw [Finset.filter_insert,if_pos rfl,Finset.card_insert_of_notMem hi']
        exact (Finset.card_insert_le _ _).trans (by omega)
      · rw [Finset.filter_insert,if_neg h]
        exact (insert_load_other S hM (Ne.symm h) avoid).trans (max_le ((q2 M).trans (Nat.le_add_right _ _)) (bound M hM))

end
end FocusPlant

end

section

/- A geometric extension of any five-free finite system, preserving old
four-point traces and adding exact spokes to three freely chosen foci. -/
namespace FocusPlant
open ThreeFocus EuclideanGeometry
open scoped Classical
noncomputable section

lemma mono_load {S U : Finset Plane} (h : S ⊆ U) (M : Line) : load S M ≤ load U M :=
  Finset.card_le_card (Finset.filter_subset_filter _ h)

lemma strict_load {S U : Finset Plane} (h : S ⊆ U) {M : Line} {p : Plane}
    (pm : p ∈ M) (pu : p ∈ U) (ps : p ∉ S) : load S M < load U M := by
  classical
  have sub : insert p (S.filter (· ∈ M)) ⊆ U.filter (· ∈ M) := by
    intro q hq
    rcases Finset.mem_insert.mp hq with rfl | qmem
    · exact Finset.mem_filter.mpr ⟨pu,pm⟩
    · exact Finset.filter_subset_filter _ h qmem
  have le := Finset.card_le_card sub
  simp [ps] at le
  exact le

lemma on_two {S : Finset Plane} {M : Line} (bound : load S M ≤ 2)
    {a b x : Plane} (as_ : a ∈ S) (am : a ∈ M) (bs : b ∈ S) (bm : b ∈ M)
    (xs : x ∈ S) (xm : x ∈ M) (hab : a ≠ b) : x = a ∨ x = b := by
  classical
  by_contra! h
  have sub : ({x,a,b} : Finset Plane) ⊆ S.filter (· ∈ M) := by
    intro y hy
    simp only [Finset.mem_insert,Finset.mem_singleton] at hy
    rcases hy with rfl | rfl | rfl
    · exact Finset.mem_filter.mpr ⟨xs,xm⟩
    · exact Finset.mem_filter.mpr ⟨as_,am⟩
    · exact Finset.mem_filter.mpr ⟨bs,bm⟩
  have le := Finset.card_le_card sub
  simp [h.1,h.2,hab] at le
  unfold load at bound
  omega

lemma nc_load {S : Finset Plane} (nc : NonCollinearFor 5 (S : Set Plane)) (M : Line) (pr : proper M) :
    load S M ≤ 4 := by
  classical
  by_contra! h
  obtain ⟨B,sub,card⟩ := Finset.exists_subset_card_eq (s:=S.filter (· ∈ M)) (show 5 ≤ _ by exact h)
  apply nc (B : Set Plane) (fun x hx => (Finset.mem_filter.mp (sub hx)).1) B.finite_toSet (by simpa using card)
  obtain ⟨x,y,_,rfl⟩ := pr
  rw [collinear_iff_exists_forall_eq_smul_vadd]
  refine ⟨x,y-x,?_⟩
  intro z hz
  obtain ⟨t,rfl⟩ := mem_affineSpan_pair_iff_exists_lineMap_eq.mp (Finset.mem_filter.mp (sub hz)).2
  exact ⟨t,rfl⟩

abbrev I (W : Finset Plane) := Fin 3 × ↥W
def edge {W : Finset Plane} (a : Fin 3 → Plane) (i : I W) := line[ℝ,a i.1,(i.2:Plane)]

structure Plant (S W : Finset Plane) where
  foci : Fin 3 → Plane
  aux : I W × Bool → Plane
  U : Finset Plane
  injF : Function.Injective foci
  injA : Function.Injective aux
  old : S ⊆ U
  focusIn : ∀ i, foci i ∈ U
  focusOut : ∀ i, foci i ∉ S
  auxIn : ∀ s, aux s ∈ U
  auxOut : ∀ s, aux s ∉ S
  separate : ∀ i s, foci i ≠ aux s
  cap : ∀ M, proper M → load U M ≤ 4
  unchanged : ∀ M, proper M → 2 ≤ load S M → load U M = load S M
  onSpoke : ∀ i b, aux (i,b) ∈ edge foci i
  noncol : foci 2 ∉ line[ℝ,foci 0,foci 1]
  off : ∀ w ∈ W, ∀ i j, i ≠ j → w ∉ line[ℝ,foci i,foci j]
  size : U.card = S.card + 3 + 6*W.card

theorem geometric_plant (S W : Finset Plane) (sw : W ⊆ S) (nc : NonCollinearFor 5 (S : Set Plane)) :
    Nonempty (Plant S W) := by
  classical
  obtain ⟨F,fc,ds,bd⟩ := free_foci S 3
  let iso := F.equivFinOfCardEq fc
  let a (i : Fin 3) : Plane := iso.symm i
  have ia : Function.Injective a := Subtype.val_injective.comp iso.symm.injective
  have af (i) : a i ∈ F := (iso.symm i).property
  have aout (i) : a i ∉ S := Finset.disjoint_left.mp ds (af i)
  let B := S ∪ F
  have sub : S ⊆ B := Finset.subset_union_left
  have ab (i) : a i ∈ B := Finset.mem_union_right _ (af i)
  have wb (w : ↥W) : (w : Plane) ∈ B := sub (sw w.property)
  have aw (i) (w : ↥W) : a i ≠ w := fun h => aout i (h.symm ▸ sw w.property)
  have low (M : Line) (pr : proper M) (i) (hm : a i ∈ M) : load B M ≤ 2 := by
    have hh := strict_load sub hm (ab i) (aout i)
    have ub := bd M pr
    change load B M ≤ _ at ub
    omega
  have ep (i : I W) : proper (edge a i) := ⟨_,_,aw _ _,rfl⟩
  have eqedge : Function.Injective (edge (W:=W) a) := by
    intro i j hij
    have al (i : I W) : a i.1 ∈ edge a i := left_mem_affineSpan_pair _ _ _
    have wl (i : I W) : (i.2:Plane) ∈ edge a i := right_mem_affineSpan_pair _ _ _
    have lo := low _ (ep i) _ (al i)
    have h1 := on_two lo (ab i.1) (al i) (wb i.2) (wl i) (ab j.1) (hij.symm ▸ al j) (aw _ _)
    have h2 := on_two lo (ab i.1) (al i) (wb i.2) (wl i) (wb j.2) (hij.symm ▸ wl j) (aw _ _)
    exact Prod.ext (ia ((h1.resolve_right (aw _ _)).symm))
      (Subtype.ext ((h2.resolve_left (aw _ _).symm).symm))
  let L (s : I W × Bool) := edge a s.1
  let quota (M : Line) := max 2 (load S M)
  obtain ⟨f,fi,valid,ub⟩ := pack_over B L Finset.univ quota (fun _ => le_max_left _ _) bd (fun i => ep i.1)
  let U := B ∪ Finset.univ.image f
  have bU : B ⊆ U := Finset.subset_union_left
  have inj : Function.Injective f := by simpa [Set.injOn_univ] using fi
  have outside (s) : f s ∉ B := (valid s (Finset.mem_univ _)).2
  have slots (M : Line) : ((Finset.univ : Finset (I W × Bool)).filter (fun s => L s = M)).card ≤ 2 := by
    let J := (Finset.univ : Finset (I W × Bool)).filter (fun s => L s = M)
    change J.card ≤ 2
    have binj : Set.InjOn (Prod.snd : I W × Bool → Bool) (J : Set (I W × Bool)) := by
      intro p hp q hq eq
      exact Prod.ext (eqedge ((Finset.mem_filter.mp hp).2.trans (Finset.mem_filter.mp hq).2.symm)) eq
    rw [← Finset.card_image_of_injOn binj]
    simpa using (Finset.card_le_univ (J.image Prod.snd))
  have noOld (M : Line) (pr : proper M) (hm : 2 ≤ load S M) (i : I W) : edge a i ≠ M := by
    intro eq
    have hu : a i.1 ∈ M := eq ▸ left_mem_affineSpan_pair ℝ _ _
    have l := low M pr i.1 hu
    have gt := strict_load sub hu (ab i.1) (aout i.1)
    omega
  have unchanged (M : Line) (pr : proper M) (hm : 2 ≤ load S M) : load U M = load S M := by
    have h := ub M pr
    have no (s : I W × Bool) : L s ≠ M := noOld M pr hm s.1
    apply le_antisymm _ (mono_load (sub.trans bU) M)
    simpa [no,quota,max_eq_right hm] using h
  have afresh (i j : Fin 3) (hne : i ≠ j) : a i ≠ a j := fun eq => hne (ia eq)
  have side (i j : Fin 3) (hne : i ≠ j) : proper (line[ℝ,a i,a j]) := ⟨_,_,afresh i j hne,rfl⟩
  refine ⟨⟨a,f,U,ia,inj,sub.trans bU,fun i => bU (ab i),aout,
    fun s => Finset.mem_union_right _ (Finset.mem_image_of_mem f (Finset.mem_univ s)),
    fun s h => outside s (sub h), fun i s h => outside s (h ▸ ab i),?_,unchanged,
    fun i b => (valid (i,b) (Finset.mem_univ _)).1,?_,?_,?_⟩⟩
  · intro M pr
    by_cases hm : 2 ≤ load S M
    · rw [unchanged M pr hm]; exact nc_load nc M pr
    · have h := ub M pr
      change load U M ≤ max 2 (load S M) + _ at h
      have two := slots M
      omega
  · intro h
    have l := low _ (side 0 1 (by decide)) 0 (left_mem_affineSpan_pair _ _ _)
    have alt := on_two l (ab 0) (left_mem_affineSpan_pair _ _ _) (ab 1) (right_mem_affineSpan_pair _ _ _)
      (ab 2) h (afresh 0 1 (by decide))
    exact alt.elim (afresh 2 0 (by decide)) (afresh 2 1 (by decide))
  · intro w hw i j ne hm
    have l := low _ (side i j ne) i (left_mem_affineSpan_pair _ _ _)
    have alt := on_two l (ab i) (left_mem_affineSpan_pair _ _ _) (ab j) (right_mem_affineSpan_pair _ _ _)
      (sub (sw hw)) hm (afresh i j ne)
    exact alt.elim (fun eq => aout _ (eq ▸ sw hw)) (fun eq => aout _ (eq ▸ sw hw))
  · have dis : Disjoint B (Finset.univ.image f) := by
      apply Finset.disjoint_left.mpr
      intro x hx hy
      obtain ⟨s,_,rfl⟩ := Finset.mem_image.mp hy
      exact outside s hx
    rw [show U = B ∪ Finset.univ.image f from rfl,Finset.card_union_of_disjoint dis,
      show B = S ∪ F from rfl,Finset.card_union_of_disjoint ds.symm,fc,Finset.card_image_of_injective _ inj]
    simp [I]; ring
end
end FocusPlant

end

section

/- Augmenting a rainbow quadruple system by three common foci while
retaining every input row and its neighborhood degrees. -/
namespace FocusPlant
open ThreeFocus EuclideanGeometry
open scoped Classical
noncomputable section

structure Augmented (C : Core) where
  R : Core
  f : Fin 3 → Plane
  inj : Function.Injective f
  in0 : ∀ i, f i ∈ R.V0
  noncol : f 2 ∉ line[ℝ,f 0,f 1]
  off : ∀ w ∈ R.V2, ∀ i j, i ≠ j → w ∉ line[ℝ,f i,f j]
  common : ∀ w ∈ R.V2, ∀ i, ∃ q ∈ R.Q, q.1 = f i ∧ q.2.2.1 = w
  marked : R.V2 = C.V2
  size : R.V.card = C.V.card + 3 + 6*C.V2.card
  degree : ∀ w : Plane,
    (C.Q.filter (fun q => q.2.2.1 = w)).card ≤ (R.Q.filter (fun q => q.2.2.1 = w)).card

theorem augment (C : Core) : Nonempty (Augmented C) := by
  classical
  obtain ⟨P⟩ := geometric_plant C.V C.V2 C.s2 C.fiveFree
  let F := Finset.univ.image P.foci
  let aux (b : Bool) (i : I C.V2) := P.aux (i,b)
  let A (b : Bool) := Finset.univ.image (aux b)
  let points0 := C.V0 ∪ F
  let points1 := C.V1 ∪ A false
  let points3 := C.V3 ∪ A true
  let tuple (i : I C.V2) : Quad := (P.foci i.1, aux false i, (i.2:Plane), aux true i)
  let Q := C.Q ∪ Finset.univ.image tuple
  have focus (i) : P.foci i ∈ F := Finset.mem_image_of_mem _ (Finset.mem_univ i)
  have sat (i) (b) : aux b i ∈ A b := Finset.mem_image_of_mem _ (Finset.mem_univ i)
  have fsub : F ⊆ P.U := by
    intro x hx; obtain ⟨i,_,rfl⟩ := Finset.mem_image.mp hx; exact P.focusIn i
  have asub (b) : A b ⊆ P.U := by
    intro x hx; obtain ⟨i,_,rfl⟩ := Finset.mem_image.mp hx; exact P.auxIn _
  have fd : Disjoint F C.V := by
    apply Finset.disjoint_left.mpr
    intro x hx; obtain ⟨i,_,rfl⟩ := Finset.mem_image.mp hx; exact P.focusOut i
  have ad (b) : Disjoint (A b) C.V := by
    apply Finset.disjoint_left.mpr
    intro x hx; obtain ⟨i,_,rfl⟩ := Finset.mem_image.mp hx; exact P.auxOut _
  have fa (b) : Disjoint F (A b) := by
    apply Finset.disjoint_left.mpr
    intro x hx ha
    obtain ⟨i,_,rfl⟩ := Finset.mem_image.mp hx
    obtain ⟨j,_,eq⟩ := Finset.mem_image.mp ha
    exact P.separate i _ eq.symm
  have aa : Disjoint (A false) (A true) := by
    apply Finset.disjoint_left.mpr
    intro x hx ha
    obtain ⟨i,_,rfl⟩ := Finset.mem_image.mp hx
    obtain ⟨j,_,eq⟩ := Finset.mem_image.mp ha
    have eq' := congrArg Prod.snd (P.injA eq)
    contradiction
  have s0 : points0 ⊆ P.U := Finset.union_subset (C.s0.trans P.old) fsub
  have s1 : points1 ⊆ P.U := Finset.union_subset (C.s1.trans P.old) (asub false)
  have s2 := C.s2.trans P.old
  have s3 : points3 ⊆ P.U := Finset.union_subset (C.s3.trans P.old) (asub true)
  have d01 : Disjoint points0 points1 := by
    exact Finset.disjoint_union_left.mpr ⟨Finset.disjoint_union_right.mpr ⟨C.d01,(ad false).symm.mono_left C.s0⟩,
      Finset.disjoint_union_right.mpr ⟨fd.mono_right C.s1,fa false⟩⟩
  have d02 : Disjoint points0 C.V2 := Finset.disjoint_union_left.mpr ⟨C.d02,fd.mono_right C.s2⟩
  have d03 : Disjoint points0 points3 :=
    Finset.disjoint_union_left.mpr ⟨Finset.disjoint_union_right.mpr ⟨C.d03,(ad true).symm.mono_left C.s0⟩,
      Finset.disjoint_union_right.mpr ⟨fd.mono_right C.s3,fa true⟩⟩
  have d12 : Disjoint points1 C.V2 := Finset.disjoint_union_left.mpr ⟨C.d12,(ad false).mono_right C.s2⟩
  have d13 : Disjoint points1 points3 :=
    Finset.disjoint_union_left.mpr ⟨Finset.disjoint_union_right.mpr ⟨C.d13,(ad true).symm.mono_left C.s1⟩,
      Finset.disjoint_union_right.mpr ⟨(ad false).mono_right C.s3,aa⟩⟩
  have d23 : Disjoint C.V2 points3 :=
    Finset.disjoint_union_right.mpr ⟨C.d23,(ad true).symm.mono_left C.s2⟩
  have ndis {X Y : Finset Plane} {x y} (d : Disjoint X Y) (hx : x ∈ X) (hy : y ∈ Y) : x ≠ y :=
    fun h => Finset.disjoint_left.mp d hx (h.symm ▸ hy)
  have finishRow (q : Quad) (h0 : q.1 ∈ points0) (h1 : q.2.1 ∈ points1) (h2 : q.2.2.1 ∈ C.V2)
      (h3 : q.2.2.2 ∈ points3) (w : q.2.2.1 ∈ line[ℝ,q.1,q.2.1])
      (v : q.2.2.2 ∈ line[ℝ,q.1,q.2.1]) : row P.U points0 points1 C.V2 points3 q := by
    have neq := ndis d01 h0 h1
    exact ⟨h0,h1,h2,h3,four_line (s0 h0) (s1 h1) (s2 h2) (s3 h3) neq
      (ndis d02 h0 h2) (ndis d03 h0 h3) (ndis d12 h1 h2) (ndis d13 h1 h3)
      (ndis d23 h2 h3) w v (P.cap _ ⟨_,_,neq,rfl⟩),w,v⟩
  have rows (q) (hq : q ∈ Q) : row P.U points0 points1 C.V2 points3 q := by
    rcases Finset.mem_union.mp hq with old | new
    · obtain ⟨h0,h1,h2,h3,_,w,v⟩ := C.rows q old
      exact finishRow q (Finset.mem_union_left _ h0) (Finset.mem_union_left _ h1) h2 (Finset.mem_union_left _ h3) w v
    · obtain ⟨i,_,rfl⟩ := Finset.mem_image.mp new
      have eq : line[ℝ,P.foci i.1,aux false i] = edge P.foci i :=
        affineSpan_pair_eq_of_mem_of_mem_of_ne (left_mem_affineSpan_pair _ _ _) (P.onSpoke i false) (P.separate _ _)
      apply finishRow _ (Finset.mem_union_right _ (focus _)) (Finset.mem_union_right _ (sat _ _))
        i.2.property (Finset.mem_union_right _ (sat _ _))
      · change (i.2:Plane) ∈ line[ℝ,P.foci i.1,aux false i]
        rw [eq]; exact right_mem_affineSpan_pair _ _ _
      · change aux true i ∈ line[ℝ,P.foci i.1,aux false i]
        rw [eq]; exact P.onSpoke i true
  have newpair (i j : I C.V2) (eq : samePair (tuple i) (tuple j)) : tuple i = tuple j := by
    have ai (b : Bool) : Function.Injective (aux b) := fun _ _ eq => congrArg Prod.fst (P.injA eq)
    apply congrArg tuple
    rcases eq with h | h | h | h | h | h
    · exact ai false h.2
    · exact Prod.ext (P.injF h.1) (Subtype.ext h.2)
    · exact ai true h.2
    · exact ai false h.1
    · exact ai false h.1
    · exact ai true h.2
  have mixed (q) (hq : q ∈ C.Q) (i : I C.V2) : ¬ samePair q (tuple i) := by
    obtain ⟨h0,h1,_,h3,_⟩ := C.rows q hq
    have n0 : q.1 ≠ (tuple i).1 := ndis (fd.symm) (C.s0 h0) (focus _)
    have n1 : q.2.1 ≠ (tuple i).2.1 := ndis (ad false).symm (C.s1 h1) (sat _ _)
    have n3 : q.2.2.2 ≠ (tuple i).2.2.2 := ndis (ad true).symm (C.s3 h3) (sat _ _)
    unfold samePair
    tauto
  have pair (q) (hq : q ∈ Q) (r) (hr : r ∈ Q) (eq : samePair q r) : q = r := by
    rcases Finset.mem_union.mp hq with qo | qn <;> rcases Finset.mem_union.mp hr with ro | rn
    · exact C.pairInj q qo r ro eq
    · obtain ⟨i,_,rfl⟩ := Finset.mem_image.mp rn
      exact False.elim (mixed _ qo i eq)
    · obtain ⟨i,_,rfl⟩ := Finset.mem_image.mp qn
      exact False.elim (mixed _ ro i (by simpa only [samePair,eq_comm] using eq))
    · obtain ⟨i,_,rfl⟩ := Finset.mem_image.mp qn
      obtain ⟨j,_,rfl⟩ := Finset.mem_image.mp rn
      exact newpair i j eq
  let R : Core := ⟨P.U,points0,points1,C.V2,points3,Q,noncol_of_load P.cap,
    s0,s1,s2,s3,d01,d02,d03,d12,d13,d23,rows,pair⟩
  refine ⟨⟨R,P.foci,P.injF,fun i => Finset.mem_union_right _ (focus i),P.noncol,P.off,?_,rfl,P.size,?_⟩⟩
  · intro w hw i
    let j : I C.V2 := (i,⟨w,hw⟩)
    exact ⟨tuple j,Finset.mem_union_right _ (Finset.mem_image_of_mem tuple (Finset.mem_univ j)),rfl,rfl⟩
  · intro w
    exact Finset.card_le_card (Finset.filter_subset_filter _ (Finset.subset_union_left (s₂:=Finset.univ.image tuple)))
end
end FocusPlant

end

section

/- Quantitative minimum-degree rainbow cores from the Solymosi–Stojaković lower bound.
The finite coloring argument uses Jwolf52's finite color-count and pruning lemmas.
Quadruple extraction specializes the proof in merged #46154. -/
namespace OMA.RainbowCore
open EuclideanGeometry Finset
open scoped Classical
abbrev Quad := ℝ² × ℝ² × ℝ² × ℝ²
def Rows (V V0 V1 V2 V3 : Finset ℝ²) (Q : Finset Quad) : Prop :=
  ∀ q ∈ Q, q.1 ∈ V0 ∧ q.2.1 ∈ V1 ∧ q.2.2.1 ∈ V2 ∧ q.2.2.2 ∈ V3 ∧
      line[ℝ,q.1,q.2.1] ∈ linesWithPointsFor 4 (V : Set ℝ²) ∧
      q.2.2.1 ∈ line[ℝ,q.1,q.2.1] ∧ q.2.2.2 ∈ line[ℝ,q.1,q.2.1]
def Pairs (Q : Finset Quad) : Prop :=
  ∀ q ∈ Q, ∀ r ∈ Q,
      (q.1 = r.1 ∧ q.2.1 = r.2.1) ∨ (q.1 = r.1 ∧ q.2.2.1 = r.2.2.1) ∨
      (q.1 = r.1 ∧ q.2.2.2 = r.2.2.2) ∨ (q.2.1 = r.2.1 ∧ q.2.2.1 = r.2.2.1) ∨
      (q.2.1 = r.2.1 ∧ q.2.2.2 = r.2.2.2) ∨ (q.2.2.1 = r.2.2.1 ∧ q.2.2.2 = r.2.2.2) → q = r
structure Data (V V0 V1 V2 V3 : Finset ℝ²) (Q : Finset Quad) (d : ℕ) : Prop where
  nc : NonCollinearFor 5 (V : Set ℝ²)
  sub0 : V0 ⊆ V
  sub1 : V1 ⊆ V
  sub2 : V2 ⊆ V
  sub3 : V3 ⊆ V
  d01 : Disjoint V0 V1
  d02 : Disjoint V0 V2
  d03 : Disjoint V0 V3
  d12 : Disjoint V1 V2
  d13 : Disjoint V1 V3
  d23 : Disjoint V2 V3
  rows : Rows V V0 V1 V2 V3 Q
  pairs : Pairs Q
  degree : ∀ w ∈ V2, d ≤ (Q.filter (fun q => q.2.2.1 = w)).card

open OMA.R_Erdos101_erdos_101_R4_H2_R1 in
private theorem encode (V V0 V1 V2 V3 : Finset ℝ²) (d : ℕ)
    (d01 : Disjoint V0 V1) (d02 : Disjoint V0 V2) (d03 : Disjoint V0 V3)
    (d12 : Disjoint V1 V2) (d13 : Disjoint V1 V3) (d23 : Disjoint V2 V3)
    (A : Finset (AffineSubspace ℝ ℝ²))
    (hA : ∀ L ∈ A, L ∈ linesWithPointsFor 4 (V : Set ℝ²) ∧
      (V0.filter (fun x => x ∈ L)).card = 1 ∧ (V1.filter (fun x => x ∈ L)).card = 1 ∧
      (V2.filter (fun x => x ∈ L)).card = 1 ∧ (V3.filter (fun x => x ∈ L)).card = 1)
    (hdeg : ∀ p ∈ V0 ∪ V1 ∪ V2 ∪ V3, d ≤ (A.filter (fun L => p ∈ L)).card) :
    ∃ Q, Rows V V0 V1 V2 V3 Q ∧ Pairs Q ∧ ∀ w ∈ V2, d ≤ (Q.filter (fun q => q.2.2.1 = w)).card := by
  let quadOf (L : AffineSubspace ℝ ℝ²) : ℝ² × ℝ² × ℝ² × ℝ² :=
    if hL : L ∈ A then
      (rainbow_quadruple_unique (hA L hL).2.1 (hA L hL).2.2.1
        (hA L hL).2.2.2.1 (hA L hL).2.2.2.2).choose
    else (0, 0, 0, 0)
  have hquad_spec : ∀ L (hL : L ∈ A),
      let q := quadOf L
      q.1 ∈ V0 ∧ q.2.1 ∈ V1 ∧ q.2.2.1 ∈ V2 ∧ q.2.2.2 ∈ V3 ∧
      q.1 ∈ L ∧ q.2.1 ∈ L ∧ q.2.2.1 ∈ L ∧ q.2.2.2 ∈ L := by
    intro L hL
    dsimp only [quadOf]
    rw [dif_pos hL]
    exact (rainbow_quadruple_unique (hA L hL).2.1 (hA L hL).2.2.1
      (hA L hL).2.2.2.1 (hA L hL).2.2.2.2).choose_spec.1
  have hline_of_quad : ∀ L (hL : L ∈ A), line[ℝ, (quadOf L).1, (quadOf L).2.1] = L := by
    intro L hL
    have hs := hquad_spec L hL
    have hne : (quadOf L).1 ≠ (quadOf L).2.1 := fun h => Finset.disjoint_left.mp d01 hs.1 (h ▸ hs.2.1)
    exact OMA.R_Erdos101_erdos_101_R4.line_through (hA L hL).1 hs.2.2.2.2.1 hs.2.2.2.2.2.1 hne
  have hquad_inj : Set.InjOn quadOf (A : Set (AffineSubspace ℝ ℝ²)) := by
    intro L1 hL1 L2 hL2 heq
    have h1eq := hline_of_quad L1 hL1
    have h2eq := hline_of_quad L2 hL2
    rw [← h1eq, ← h2eq, heq]
  let Q : Finset (ℝ² × ℝ² × ℝ² × ℝ²) := A.image quadOf
  have hQmem : ∀ q ∈ Q, q.1 ∈ V0 ∧ q.2.1 ∈ V1 ∧ q.2.2.1 ∈ V2 ∧ q.2.2.2 ∈ V3 ∧
      line[ℝ, q.1, q.2.1] ∈ linesWithPointsFor 4 (V : Set ℝ²) ∧
      q.2.2.1 ∈ line[ℝ, q.1, q.2.1] ∧ q.2.2.2 ∈ line[ℝ, q.1, q.2.1] := by
    intro q hq
    obtain ⟨L, hLA, rfl⟩ := Finset.mem_image.mp hq
    have hs := hquad_spec L hLA
    have hLeq := hline_of_quad L hLA
    refine ⟨hs.1, hs.2.1, hs.2.2.1, hs.2.2.2.1, hLeq.symm ▸ (hA L hLA).1,
      hLeq.symm ▸ hs.2.2.2.2.2.2.1, hLeq.symm ▸ hs.2.2.2.2.2.2.2⟩
  have hQpair_inj : ∀ q ∈ Q, ∀ r ∈ Q,
      (q.1 = r.1 ∧ q.2.1 = r.2.1) ∨ (q.1 = r.1 ∧ q.2.2.1 = r.2.2.1) ∨
      (q.1 = r.1 ∧ q.2.2.2 = r.2.2.2) ∨ (q.2.1 = r.2.1 ∧ q.2.2.1 = r.2.2.1) ∨
      (q.2.1 = r.2.1 ∧ q.2.2.2 = r.2.2.2) ∨ (q.2.2.1 = r.2.2.1 ∧ q.2.2.2 = r.2.2.2) →
      q = r := by
    intro q hq r hr hpair
    obtain ⟨L1, hL1, rfl⟩ := Finset.mem_image.mp hq
    obtain ⟨L2, hL2, rfl⟩ := Finset.mem_image.mp hr
    exact quadruples_pair_inj d01 d02 d03 d12 d13 d23 (hA L1 hL1).1 (hA L2 hL2).1
      (hA L1 hL1).2.1 (hA L1 hL1).2.2.1 (hA L1 hL1).2.2.2.1 (hA L1 hL1).2.2.2.2
      (hquad_spec L1 hL1) (hquad_spec L2 hL2) hpair
  have hQ02_inj : ∀ q ∈ Q, ∀ r ∈ Q, q.1 = r.1 → q.2.2.1 = r.2.2.1 → q = r := by
    intro q hq r hr e0 e2
    exact hQpair_inj q hq r hr (Or.inr (Or.inl ⟨e0, e2⟩))
  have hQdeg2 : ∀ p ∈ V2, d ≤ (Q.filter (fun q => q.2.2.1 = p)).card := by
    intro p hpV2
    have hpU : p ∈ V0 ∪ V1 ∪ V2 ∪ V3 :=
      Finset.mem_union_left _ (Finset.mem_union_right _ hpV2)
    have hdegp := hdeg p hpU
    have hsub : (A.filter (fun L => p ∈ L)).image quadOf ⊆ Q.filter (fun q => q.2.2.1 = p) := by
      intro q hq
      obtain ⟨L, hLf, rfl⟩ := Finset.mem_image.mp hq
      obtain ⟨hLA, hpL⟩ := Finset.mem_filter.mp hLf
      refine Finset.mem_filter.mpr ⟨Finset.mem_image_of_mem quadOf hLA, ?_⟩
      have hs := hquad_spec L hLA
      obtain ⟨u, _, hu⟩ := exists_unique_of_card_eq_one (hA L hLA).2.2.2.1
      have h1 : (quadOf L).2.2.1 = u := hu _ ⟨hs.2.2.1, hs.2.2.2.2.2.2.1⟩
      have h2 : p = u := hu _ ⟨hpV2, hpL⟩
      exact h1.trans h2.symm
    have hcard_le : (A.filter (fun L => p ∈ L)).card ≤ (Q.filter (fun q => q.2.2.1 = p)).card := by
      rw [← Finset.card_image_of_injOn (hquad_inj.mono (Finset.coe_subset.mpr (Finset.filter_subset _ A)))]
      exact Finset.card_le_card hsub
    have hcard_leR : ((A.filter (fun L => p ∈ L)).card : ℝ) ≤
        ((Q.filter (fun q => q.2.2.1 = p)).card : ℝ) := by exact_mod_cast hcard_le
    exact hdegp.trans hcard_le
  exact ⟨Q,hQmem,hQpair_inj,hQdeg2⟩

open OMA.Erdos101Rainbow in
theorem finite_core (S : Finset ℝ²) (d : ℕ) (hN : 4 ≤ S.card)
    (nc : NonCollinearFor 5 (S : Set ℝ²))
    (rich : 64 * S.card * d < (linesWithPointsFor 4 (S : Set ℝ²)).ncard) :
    ∃ U Z X W T : Finset ℝ², ∃ Q : Finset Quad,
      U ⊆ S ∧ d ≤ U.card ∧ 4 ≤ U.card ∧ U.card ≤ 4 * W.card ∧ Data U Z X W T Q d := by
  classical
  let Ls := (four_lines_finite S).toFinset
  have memLs : ∀ L, L ∈ Ls ↔ L ∈ linesWithPointsFor 4 (S : Set ℝ²) := fun L => by simp [Ls]
  have four : ∀ L ∈ Ls, (S.filter (fun p => p ∈ L)).card = 4 := fun L hL => four_points ((memLs L).mp hL)
  let P : AffineSubspace ℝ ℝ² → Finset S := fun L => Finset.univ.filter (fun x : S => (x : ℝ²) ∈ L)
  have hPmap : ∀ L, (P L).map (Function.Embedding.subtype _) = S.filter (fun p => p ∈ L) := by
    intro L; ext p; simp [P, and_comm]
  have hPcard : ∀ L ∈ Ls, (P L).card = 4 := fun L hL => by
    rw [← Finset.card_map (Function.Embedding.subtype _), hPmap, four L hL]
  obtain ⟨c, hc⟩ := exists_good_colouring Ls P hPcard (by simp; omega)
  let col : ℝ² → Fin 4 := fun p => if h : p ∈ S then c ⟨p, h⟩ else 0
  set R := Ls.filter (fun L => Set.InjOn c (P L : Set S)) with hR
  let Vi : Fin 4 → Finset ℝ² := fun i => S.filter (fun p => col p = i)
  have key : ∀ L ∈ R, ∀ i, ((Vi i).filter (fun p => p ∈ L)).card = 1 := by
    intro L hL i
    obtain ⟨hL1, hinj⟩ := Finset.mem_filter.mp hL
    have hmap : (Vi i).filter (fun p => p ∈ L) =
        ((P L).filter (fun x => c x = i)).map (Function.Embedding.subtype _) := by
      ext p
      simp only [Vi, col, P, Finset.mem_filter, Finset.mem_map, Finset.mem_univ, true_and,
        Function.Embedding.coe_subtype]
      constructor
      · rintro ⟨⟨hpV, hcol⟩, hpL⟩
        refine ⟨⟨p, hpV⟩, ⟨hpL, ?_⟩, rfl⟩
        simpa [hpV] using hcol
      · rintro ⟨x, ⟨hxL, hcx⟩, rfl⟩
        exact ⟨⟨x.2, by simp [x.2, hcx]⟩, hxL⟩
    rw [hmap, Finset.card_map]
    exact fiber_one _ (hPcard L hL1) c hinj i

  have hstart : R.filter (fun L => ∀ p ∈ S, p ∈ L → p ∈ S) = R :=
    Finset.filter_true_of_mem (fun L _ p hp _ => hp)
  obtain ⟨U, hUS, size, degree⟩ := prune S R (fun L p => p ∈ L) d S (subset_refl _)
    (by rw [hstart]; simp)
  let A := R.filter (fun L => ∀ p ∈ S, p ∈ L → p ∈ U)
  let C : Fin 4 → Finset ℝ² := fun i => U.filter (fun p => col p = i)
  have sub (i) : C i ⊆ U := filter_subset _ _
  have dis {i j} (h : i ≠ j) : Disjoint (C i) (C j) :=
    disjoint_filter.mpr fun p _ hi hj => h (hi.symm.trans hj)
  have valid (L) (hL : L ∈ A) : L ∈ linesWithPointsFor 4 (U : Set ℝ²) := by
    obtain ⟨hr,all⟩ := mem_filter.mp hL
    apply OMA.R_Erdos101_erdos_101_R4.line_mem_four_of_subset hUS
      ((memLs L).mp (mem_filter.mp hr).1)
    intro p hp
    exact all p (mem_filter.mp hp).1 (mem_filter.mp hp).2
  have colors (L) (hL : L ∈ A) (i) : ((C i).filter (fun p => p ∈ L)).card = 1 := by
    obtain ⟨hr,all⟩ := mem_filter.mp hL
    rw [← key L hr i]
    congr 1
    ext p
    simp only [C,Vi,mem_filter]
    exact ⟨fun ⟨⟨hu,hi⟩,hl⟩ => ⟨⟨hUS hu,hi⟩,hl⟩,
      fun ⟨⟨hs,hi⟩,hl⟩ => ⟨⟨all p hs hl,hi⟩,hl⟩⟩
  have Apos : 0 < A.card := by
    have hcount : (linesWithPointsFor 4 (S : Set ℝ²)).ncard = Ls.card :=
      Set.ncard_eq_toFinset_card _ (four_lines_finite S)
    rw [hcount] at rich
    have small := card_le_card (sdiff_subset : S \ U ⊆ S)
    have small' := Nat.mul_le_mul_left d small
    have lower : (d : ℝ) * (S \ U).card ≤ d * (S.card : ℝ) := by exact_mod_cast small'
    change (R.card : ℝ) - d * (S \ U).card ≤ A.card at size
    have hrc : 24 * (Ls.card : ℝ) ≤ 256 * R.card := by exact_mod_cast hc
    have big : 64 * (S.card : ℝ) * d < Ls.card := by exact_mod_cast rich
    exact_mod_cast (show (0:ℝ) < A.card by nlinarith)
  obtain ⟨L,hL⟩ := card_pos.mp Apos
  have u4 : 4 ≤ U.card := by
    rw [← OMA.R_Erdos101_erdos_101_R4.four_points (valid L hL)]
    exact card_le_card (filter_subset _ _)
  obtain ⟨p,hp⟩ := card_pos.mp (by omega : 0 < U.card)
  have ud := OMA.R_Erdos101_erdos_101_R4.pencil_bound valid hp
  have hpd := degree p hp
  change d ≤ ((A.filter (fun L => p ∈ L)).card : ℝ) at hpd
  have dp : d ≤ (A.filter (fun L => p ∈ L)).card := by exact_mod_cast hpd
  obtain ⟨j,_,maximal⟩ := exists_max_image (univ : Finset (Fin 4)) (fun i => (C i).card) (by simp)
  let e := Equiv.swap (2 : Fin 4) j
  have mx : U.card ≤ 4 * (C (e 2)).card := by
    rw [show e 2 = j from Equiv.swap_apply_left _ _]
    have total : U.card = ∑ i : Fin 4, (C i).card :=
      card_eq_sum_card_fiberwise (f := col) (t := (univ : Finset (Fin 4))) (by simp)
    rw [total]
    simpa using (sum_le_sum (fun i (_ : i ∈ (univ : Finset (Fin 4))) => maximal i (mem_univ i)))
  have dis' {i j : Fin 4} (hij : i ≠ j) : Disjoint (C (e i)) (C (e j)) := dis (e.injective.ne hij)
  have un : C (e 0) ∪ C (e 1) ∪ C (e 2) ∪ C (e 3) ⊆ U :=
    union_subset (union_subset (union_subset (sub _) (sub _)) (sub _)) (sub _)
  obtain ⟨Q,rows,pairs,degs⟩ := encode U (C (e 0)) (C (e 1)) (C (e 2)) (C (e 3)) d
    (dis' (by decide)) (dis' (by decide)) (dis' (by decide))
    (dis' (by decide)) (dis' (by decide)) (dis' (by decide)) A
    (fun L hL => ⟨valid L hL,colors L hL _,colors L hL _,colors L hL _,colors L hL _⟩)
    (fun p hp => by exact_mod_cast degree p (un hp))
  refine ⟨U,C (e 0),C (e 1),C (e 2),C (e 3),Q,hUS,by omega,u4,mx,?_⟩
  exact ⟨fun B hB => nc B (hB.trans (coe_subset.mpr hUS)), sub _,sub _,sub _,sub _,
    dis' (by decide),dis' (by decide),dis' (by decide),dis' (by decide),dis' (by decide),dis' (by decide),
    rows,pairs,degs⟩
end OMA.RainbowCore

end

section

/- Elementary power conversion for core degree. -/
namespace OMA.RainbowCore
open EuclideanGeometry

theorem power_input (k N : ℕ) (hk : 1 ≤ k) : ∃ S : Finset ℝ², ∃ d : ℕ,
    NonCollinearFor 5 (S : Set ℝ²) ∧ 4 ≤ S.card ∧ N ≤ d ∧ S.card^(k-1) ≤ d^k ∧
      64*S.card*d < (linesWithPointsFor 4 (S : Set ℝ²)).ncard := by
  let s := k + 1
  let B := max (128^(2*s)+1) (max ((N+2)^s+1) 4)
  obtain ⟨S,hn,nc,lower⟩ := OMA.Erdos101Spheres.many_four_point_lines (2*s) (by dsimp [s]; omega) B
  let n := S.card
  let t := (linesWithPointsFor 4 (S : Set ℝ²)).ncard
  change B ≤ n at hn
  change n^(2*(2*s)-1) ≤ t^(2*s) at lower
  have hc : 128^(2*s) < n := by unfold B at hn; omega
  have hN : (N+2)^s < n := by unfold B at hn; omega
  have h4 : 4 ≤ n := by unfold B at hn; omega
  have nt : 0 < t := by
    by_contra! h
    have h' : t = 0 := by omega
    rw [h',zero_pow (by dsimp [s]; omega)] at lower
    have := Nat.pow_pos (show 0<n by omega) (n:=2*(2*s)-1)
    omega
  let a := 64*n
  let b := (t-1)/a
  let d := max 1 b
  have ha : 0 < a := by dsimp [a]; omega
  have db : b ≤ d := le_max_right _ _
  have dpos : 1 ≤ d := le_max_left _ _
  have rem := Nat.mod_lt (t-1) ha
  have decomp := Nat.div_add_mod (t-1) a
  change a*b + (t-1)%a = t-1 at decomp
  have upper : t ≤ 128*n*d := calc
    t ≤ a * (b+1) := by rw [Nat.mul_add, Nat.mul_one]; omega
    _ ≤ a * (2*d) := Nat.mul_le_mul_left _ (by omega)
    _ = 128*n*d := by dsimp [a]; ring
  have corepow : n^(s-1) ≤ d^s := by
    by_contra! bad
    have top := Nat.pow_le_pow_left upper (2*s)
    have dd : d^(2*s) ≤ n^(2*(s-1)) := by
      simpa [Nat.mul_comm 2 s,Nat.mul_comm 2 (s-1),pow_mul] using Nat.pow_le_pow_left bad.le 2
    have reduce : n^(2*(2*s)-1) < n^(2*(2*s)-1) := calc
      n^(2*(2*s)-1) ≤ (128*n*d)^(2*s) := lower.trans top
      _ = 128^(2*s)*n^(2*s)*d^(2*s) := by simp only [mul_pow]
      _ ≤ 128^(2*s)*n^(2*s)*n^(2*(s-1)) := Nat.mul_le_mul_left _ dd
      _ < n*n^(2*s)*n^(2*(s-1)) := by gcongr
      _ = n^(2*(2*s)-1) := by
        rw [← pow_succ',←pow_add]
        congr 1
        dsimp [s]
        omega
    exact (Nat.lt_irrefl _) reduce
  have nle : n ≤ n^(s-1) := Nat.le_pow (by dsimp [s]; omega)
  have nd : N+2 < d := by
    by_contra! h
    have := Nat.pow_le_pow_left h s
    omega
  have db' : d=b := by dsimp [d]; omega
  have grow : n^(k-1) ≤ d^k := by
    by_cases dn : n ≤ d
    · calc
        n^(k-1) ≤ n^k := Nat.pow_le_pow_right (by omega) (by omega)
        _ ≤ d^k := Nat.pow_le_pow_left dn _
    · have dk : n^(k-1)*n ≤ d^k*n := calc
        n^(k-1)*n = n^k := by rw [←pow_succ]; congr 1; omega
        _ ≤ d^(k+1) := by simpa [s] using corepow
        _ ≤ d^k*n := by rw [pow_succ]; gcongr; omega
      exact Nat.le_of_mul_le_mul_right dk (by omega)
  refine ⟨S,d,nc,h4,by omega,grow,?_⟩
  change a*d<t
  rw [db']
  omega
end OMA.RainbowCore

end

section

/- Unbounded rainbow cores witnessing each prescribed integer exponent. -/

namespace OMA.RainbowCore
open scoped Classical

theorem core_sequence (k N : ℕ) (hk : 1 ≤ k) :
    ∃ (C : FocusPlant.Core) (d : ℕ),
      N ≤ C.V.card ∧ 4 ≤ C.V.card ∧ C.V.card ≤ 4 * C.V2.card ∧
      C.V.card ^ (k - 1) ≤ d^k ∧
      ∀ w ∈ C.V2, d ≤ (C.Q.filter (fun q => q.2.2.1 = w)).card := by
  obtain ⟨S,d,nc,h4,hN,hpow,rich⟩ := power_input k N hk
  obtain ⟨U,Z,X,W,T,Q,hUS,du,u4,mx,data⟩ := finite_core S d h4 nc rich
  let C : FocusPlant.Core :=
    ⟨U,Z,X,W,T,Q,data.nc,data.sub0,data.sub1,data.sub2,data.sub3,
      data.d01,data.d02,data.d03,data.d12,data.d13,data.d23,data.rows,data.pairs⟩
  exact ⟨C,d,hN.trans du,u4,mx,(Nat.pow_le_pow_left (Finset.card_le_card hUS) _).trans hpow,
    data.degree⟩

end OMA.RainbowCore

end

section

/- Convert arbitrary integer-power lower bounds on core degrees into real
near-linear degree bounds after multiplying the number of points by a constant. -/
namespace OMA.GrowthEndpoint
open Filter

/-- Pick one integer power certificate and a threshold for the source sizes.
The loss in planting may be any fixed constant C≥1. -/
theorem absorb_planting (C α : ℝ) (hC : 1 ≤ C) (hα : α < 1) :
    ∃ k N : ℕ, 1 ≤ k ∧ ∀ n M d : ℕ, N ≤ n → n ≤ M → (M:ℝ) ≤ C*n →
      n^(k-1) ≤ d^k → (M:ℝ)^α ≤ d := by
  let a := max α 0
  have ha : a < 1 := max_lt hα zero_lt_one
  have ha0 : 0 ≤ a := le_max_right _ _
  obtain ⟨k,hk⟩ := exists_nat_gt (1 / (1-a))
  have hkpos : 0 < (k:ℝ) := lt_trans (one_div_pos.mpr (by linarith)) hk
  have hk1 : 1 ≤ k := by exact_mod_cast (show 0 < (k:ℝ) from hkpos)
  let b := ((k:ℝ)-1)/k
  have hgap : a < b := by
    apply (lt_div_iff₀ hkpos).mpr
    have := (div_lt_iff₀ (by linarith : 0 < 1-a)).mp hk
    nlinarith
  obtain ⟨R,hR⟩ := tendsto_atTop_atTop.mp (tendsto_rpow_atTop (sub_pos.mpr hgap)) (C^a)
  obtain ⟨N,hN⟩ := exists_nat_gt (max R 1)
  refine ⟨k,N,hk1,?_⟩
  intro n M d hn hM hMC hpower
  have nR : R ≤ (n:ℝ) := (le_max_left _ _).trans (hN.le.trans (by exact_mod_cast hn))
  have n1 : 1 ≤ (n:ℝ) := (le_max_right _ _).trans (hN.le.trans (by exact_mod_cast hn))
  have np : 0 < (n:ℝ) := lt_of_lt_of_le zero_lt_one n1
  have m1 : 1 ≤ (M:ℝ) := n1.trans (by exact_mod_cast hM)
  have c0 : 0 ≤ C := zero_le_one.trans hC
  calc
    (M:ℝ)^α ≤ (M:ℝ)^a := Real.rpow_le_rpow_of_exponent_le m1 (le_max_left _ _)
    _ ≤ (C*n)^a := Real.rpow_le_rpow (Nat.cast_nonneg _) hMC ha0
    _ = C^a*(n:ℝ)^a := Real.mul_rpow c0 np.le
    _ ≤ (n:ℝ)^(b-a)*(n:ℝ)^a := mul_le_mul_of_nonneg_right (hR n nR) (Real.rpow_nonneg np.le _)
    _ = (n:ℝ)^b := by rw [←Real.rpow_add np]; congr 1; ring
    _ ≤ d := by
      have pw : ((n:ℝ)^(k-1) : ℝ) ≤ (d:ℝ)^k := by exact_mod_cast hpower
      have e := Real.rpow_le_rpow (by positivity : 0 ≤ ((n:ℝ)^(k-1))) pw
        (show 0 ≤ (1:ℝ)/k by positivity)
      rw [← Real.rpow_natCast,← Real.rpow_natCast,←Real.rpow_mul np.le,
        ←Real.rpow_mul (Nat.cast_nonneg d)] at e
      simpa [b,Nat.cast_sub hk1,div_eq_mul_inv,hkpos.ne'] using e

/-- Any unbounded family of integer-power certificates after planting gives
the simultaneous conclusion with constant neighbor density and real degree
exponent for all α<1, including zero and negative α. -/
theorem growing_endpoint {X : Type*} (size neighbors degree : X → ℕ)
    (make : ∀ k N : ℕ, 1 ≤ k → ∃ x : X, ∃ n : ℕ,
      N ≤ n ∧ n ≤ size x ∧ size x ≤ 10*n ∧ size x ≤ 13*neighbors x ∧
        n^(k-1) ≤ (degree x)^k) (α : ℝ) (hα : α < 1) (L : ℕ) :
    ∃ x : X, L ≤ size x ∧ size x ≤ 13*neighbors x ∧ ((size x:ℕ):ℝ)^α ≤ degree x := by
  obtain ⟨k,N,hk,absorb⟩ := absorb_planting 10 α (by norm_num) hα
  obtain ⟨x,n,hn,lo,hi,frac,pw⟩ := make k (max L N) hk
  exact ⟨x,((le_max_left _ _).trans hn).trans lo,frac,
    absorb n (size x) (degree x) ((le_max_right _ _).trans hn) lo (by exact_mod_cast hi) pw⟩


/-- A single strictly size-increasing sequence works for every fixed exponent.
The positive-density condition holds at every term. -/
theorem diagonal_endpoint {X : Type*} (size degree : X → ℕ) (P : X → Prop)
    (family : ∀ α : ℝ, α < 1 → ∀ L : ℕ, ∃ x : X, L ≤ size x ∧
       P x ∧ (size x:ℝ)^α ≤ degree x) :
    ∃ s : ℕ → X, StrictMono (fun j => size (s j)) ∧
      (∀ j, P (s j)) ∧
      ∀ α : ℝ, α < 1 → ∀ᶠ j in atTop, (size (s j):ℝ)^α ≤ degree (s j) := by
  let a (j : ℕ) : ℝ := 1 - 1/((j:ℝ)+1)
  have lt1 (j : ℕ) : a j < 1 := by
    unfold a
    exact sub_lt_self _ (by positivity)
  choose pick prop using (fun j L => family (a j) (lt1 j) L)
  let s : ℕ → X := fun j => Nat.rec (pick 0 1) (fun i prev => pick (i+1) (size prev+1)) j
  have step (i : ℕ) : s (i+1) = pick (i+1) (size (s i)+1) := rfl
  have mono : StrictMono (fun j => size (s j)) :=
    strictMono_nat_of_lt_succ (fun j => (prop (j+1) (size (s j)+1)).1)
  have each (i : ℕ) : 1 ≤ size (s i) ∧ P (s i) ∧
      (size (s i):ℝ)^(a i) ≤ degree (s i) := by
    cases i with
    | zero => exact prop 0 1
    | succ j =>
      rw [step]
      exact ⟨(by omega : 1 ≤ size (s j)+1).trans (prop _ _).1,(prop _ _).2⟩
  refine ⟨s,mono,fun j => (each j).2.1,?_⟩
  intro α hα
  have conv : Tendsto a atTop (nhds (1:ℝ)) := by
    simpa [a] using
      (tendsto_const_nhds (x := (1:ℝ))).sub (tendsto_one_div_add_atTop_nhds_zero_nat (𝕜 := ℝ))
  filter_upwards [conv.eventually_const_lt hα] with j hj
  exact (Real.rpow_le_rpow_of_exponent_le (by exact_mod_cast (each j).1) hj.le).trans (each j).2.2


/-- Exact planting overhead improves the limiting lower neighbor density to 1/10. -/
theorem additive_density {c : ℝ} (hc : c < 1/10) :
    ∃ N : ℕ, ∀ M w : ℕ, N ≤ M → M ≤ 10*w+3 → c*(M:ℝ) ≤ w := by
  have gap : 0 < 1-10*c := by linarith
  obtain ⟨N,hN⟩ := exists_nat_gt (3/(1-10*c))
  refine ⟨N,?_⟩
  intro M w hM hw
  have hp : 3/(1-10*c) ≤ (M:ℝ) := hN.le.trans (by exact_mod_cast hM)
  have hmin := (div_le_iff₀ gap).mp hp
  have hmax : (M:ℝ) ≤ 10*(w:ℝ)+3 := by exact_mod_cast hw
  nlinarith

end OMA.GrowthEndpoint

end

section

/- Affine normalization for planted finite rainbow systems. Geometry of the
reference triangle is supplied by the public reduction in PR 50899. -/
namespace FocusPlant
open ThreeFocus EuclideanGeometry Finset
open scoped Classical
open OMA.R_Erdos101_erdos_101_R4_H2_R1_H2_R1

noncomputable def pushQ (e : Plane ≃ᵃ[ℝ] Plane) (q : Quad) : Quad :=
  (e q.1,e q.2.1,e q.2.2.1,e q.2.2.2)
noncomputable def deg (Q : Finset Quad) (w : Plane) := (Q.filter (fun q => q.2.2.1 = w)).card

noncomputable def Core.push (A : Core) (e : Plane ≃ᵃ[ℝ] Plane) : Core := by
  have hcoe : (A.V.image e : Set Plane) = e '' (A.V : Set Plane) := by ext; simp
  have dis {S T : Finset Plane} (h : Disjoint S T) : Disjoint (S.image e) (T.image e) := by
    rw [disjoint_left] at h ⊢
    intro v hs ht
    obtain ⟨p,hp,rfl⟩ := mem_image.mp hs
    obtain ⟨t,ht,he⟩ := mem_image.mp ht
    exact h hp ((e.injective he) ▸ ht)
  refine ⟨A.V.image e,A.V0.image e,A.V1.image e,A.V2.image e,A.V3.image e,A.Q.image (pushQ e),
    hcoe ▸ affineEquiv_preserves_nonCollinearFor e A.fiveFree,image_subset_image A.s0,
    image_subset_image A.s1,image_subset_image A.s2,image_subset_image A.s3,
    dis A.d01,dis A.d02,dis A.d03,dis A.d12,dis A.d13,dis A.d23,?_,?_⟩
  · intro qnew hnew
    obtain ⟨q,hq,rfl⟩ := mem_image.mp hnew
    obtain ⟨h0,h1,h2,h3,hl,hm,hn⟩ := A.rows q hq
    have mapmem {p : Plane} (hp : p ∈ line[ℝ,q.1,q.2.1]) : e p ∈ line[ℝ,e q.1,e q.2.1] := by
      obtain ⟨t,rfl⟩ := mem_affineSpan_pair_iff_exists_lineMap_eq.mp hp
      exact mem_affineSpan_pair_iff_exists_lineMap_eq.mpr
        ⟨t,(e.toAffineMap.apply_lineMap _ _ _).symm⟩
    exact ⟨mem_image_of_mem e h0,mem_image_of_mem e h1,mem_image_of_mem e h2,mem_image_of_mem e h3,
      hcoe ▸ affineEquiv_preserves_four_line e hl,mapmem hm,mapmem hn⟩
  · intro qnew hnew rnew hrnew hs
    obtain ⟨q,hq,rfl⟩ := mem_image.mp hnew
    obtain ⟨r,hr,rfl⟩ := mem_image.mp hrnew
    exact congrArg _ (A.pairInj q hq r hr (by simpa [samePair,pushQ,e.injective.eq_iff] using hs))

theorem degree_push (A : Core) (e : Plane ≃ᵃ[ℝ] Plane) (w : Plane) :
    deg (A.push e).Q (e w) = deg A.Q w := by
  change ((A.Q.image (pushQ e)).filter _).card = _
  rw [filter_image,card_image_of_injective]
  · unfold deg
    congr 1
    apply filter_congr
    intro q _
    exact e.injective.eq_iff
  · rintro ⟨a,b,c,d⟩ ⟨a',b',c',d'⟩ h
    simpa [pushQ,e.injective.eq_iff] using h

def joins (Q : Finset Quad) (f w : Plane) : Prop := ∃ q ∈ Q, q.1 = f ∧ q.2.2.1 = w

structure Canonical extends Core where
  origin : (0 : Plane) ∈ V0
  xaxis : EuclideanSpace.single 0 (1:ℝ) ∈ V0
  yaxis : EuclideanSpace.single 1 (1:ℝ) ∈ V0
  common : ∀ w ∈ V2, w 0 ≠ 0 ∧ w 1 ≠ 0 ∧ w 0+w 1 ≠ 1 ∧
    joins Q 0 w ∧ joins Q (EuclideanSpace.single 0 (1:ℝ)) w ∧
    joins Q (EuclideanSpace.single 1 (1:ℝ)) w
  degree : ℕ
  degree_le : ∀ w ∈ V2, degree ≤ deg Q w

theorem canonicalize (A : Core) (f : Fin 3 → Plane) (fi : Function.Injective f)
    (focus : ∀ i, f i ∈ A.V0) (triangle : f 2 ∉ line[ℝ,f 0,f 1])
    (off : ∀ w ∈ A.V2, ∀ i j : Fin 3, i ≠ j → w ∉ line[ℝ,f i,f j])
    (link : ∀ w ∈ A.V2, ∀ i, joins A.Q (f i) w)
    (d : ℕ) (dense : ∀ w ∈ A.V2, d ≤ deg A.Q w) :
    ∃ R : Canonical, R.V.card = A.V.card ∧ R.V2.card = A.V2.card ∧ R.degree = d := by
  obtain ⟨e,e0,e1,e2⟩ := frame_affine_equiv (fi.ne (by decide : (0:Fin 3) ≠ 1)) triangle
  let P := A.push e
  have hz (i : Fin 3) : e (f i) ∈ P.V0 := mem_image_of_mem e (focus i)
  have side (w : Plane) (hw : w ∈ A.V2) (i j : Fin 3) (hij : i ≠ j) :
      e w ∉ line[ℝ,e (f i),e (f j)] := by
    intro h
    obtain ⟨t,he⟩ := mem_affineSpan_pair_iff_exists_lineMap_eq.mp h
    apply off w hw i j hij
    exact mem_affineSpan_pair_iff_exists_lineMap_eq.mpr
      ⟨t,e.injective ((e.toAffineMap.apply_lineMap _ _ _).trans he)⟩
  have row' (w : Plane) (hw : w ∈ A.V2) (i : Fin 3) : joins P.Q (e (f i)) (e w) := by
    obtain ⟨q,hq,hf,hw⟩ := link w hw i
    exact ⟨pushQ e q,mem_image_of_mem _ hq,congrArg e hf,congrArg e hw⟩
  let core : Canonical := {
    toCore := P
    origin := e0 ▸ hz 0
    xaxis := e1 ▸ hz 1
    yaxis := e2 ▸ hz 2
    common := by
      intro v hv
      obtain ⟨w,hw,rfl⟩ := mem_image.mp hv
      obtain ⟨a,b,c⟩ := standard_triangle_sides_off
        (e0 ▸ e1 ▸ side w hw 0 1 (by decide))
        (e0 ▸ e2 ▸ side w hw 0 2 (by decide))
        (e1 ▸ e2 ▸ side w hw 1 2 (by decide))
      exact ⟨a,b,c,e0 ▸ row' _ hw 0,e1 ▸ row' _ hw 1,e2 ▸ row' _ hw 2⟩
    degree := d
    degree_le := by
      intro v hv
      obtain ⟨w,hw,rfl⟩ := mem_image.mp hv
      exact (degree_push A e w).symm ▸ dense w hw }
  exact ⟨core,card_image_of_injective _ e.injective,card_image_of_injective _ e.injective,rfl⟩

end FocusPlant

end

section

/- One sequence of canonical triangle configurations, with asymptotic
density at least 1/10 and every sublinear power degree bound eventually. -/
namespace FocusPlant
open Filter ThreeFocus

def FiniteCertificates : Prop := ∀ k N : ℕ, 1 ≤ k →
  ∃ C : Canonical, ∃ n : ℕ, N ≤ n ∧ n ≤ C.V.card ∧ C.V.card ≤ 10*n ∧
    C.V.card ≤ 10*C.V2.card+3 ∧ n^(k-1) ≤ C.degree^k

theorem all_powers (finite : FiniteCertificates) (α : ℝ) (hα : α < 1) (L : ℕ) :
    ∃ C : Canonical, L ≤ C.V.card ∧ C.V.card ≤ 10*C.V2.card+3 ∧ (C.V.card:ℝ)^α ≤ C.degree := by
  obtain ⟨k,N,hk,absorb⟩ := OMA.GrowthEndpoint.absorb_planting 10 α (by norm_num) hα
  obtain ⟨C,n,hn,lo,hi,frac,pw⟩ := finite k (max L N) hk
  exact ⟨C,((le_max_left _ _).trans hn).trans lo,frac,absorb n _ _
    ((le_max_right _ _).trans hn) lo (by exact_mod_cast hi) pw⟩

def SimultaneousGrowth : Prop := ∃ s : ℕ → Canonical,
  StrictMono (fun j => (s j).V.card) ∧
  (∀ j, (s j).V.card ≤ 10*(s j).V2.card+3) ∧
  (∀ c : ℝ, c < 1/10 → ∀ᶠ j in atTop, c*((s j).V.card:ℝ) ≤ (s j).V2.card) ∧
  ∀ α : ℝ, α < 1 → ∀ᶠ j in atTop, ∀ w ∈ (s j).V2,
    ((s j).V.card:ℝ)^α ≤ deg (s j).Q w

theorem sequence_of_certificates (finite : FiniteCertificates) : SimultaneousGrowth := by
  obtain ⟨s,mono,frac,pw⟩ := OMA.GrowthEndpoint.diagonal_endpoint
    (fun C : Canonical => C.V.card) Canonical.degree (fun C => C.V.card ≤ 10*C.V2.card+3)
    (all_powers finite)
  refine ⟨s,mono,frac,?_,?_⟩
  · intro c hc
    obtain ⟨N,hN⟩ := OMA.GrowthEndpoint.additive_density hc
    filter_upwards [mono.tendsto_atTop.eventually (eventually_ge_atTop N)] with j hj
    exact hN _ _ hj (frac j)
  · intro α ha
    filter_upwards [pw α ha] with j hj
    intro w hw
    exact hj.trans (by exact_mod_cast (s j).degree_le w hw)

end FocusPlant

end

section

/- Arbitrarily large canonical three-focus examples defeat every fixed
sublinear power degree threshold, on a single sequence at positive density. -/
namespace FocusPlant
open Filter ThreeFocus

theorem planted_certificates : FiniteCertificates := by
  intro k N hk
  obtain ⟨C,d,hn,n4,nw,pw,dense⟩ := OMA.RainbowCore.core_sequence k N hk
  obtain ⟨P⟩ := augment C
  have deep (w : Plane) (hw : w ∈ P.R.V2) : d ≤ deg P.R.Q w :=
    (dense w (P.marked ▸ hw)).trans (P.degree w)
  obtain ⟨R,rv,rw',rd⟩ := canonicalize P.R P.f P.inj P.in0 P.noncol P.off P.common d deep
  have ws : R.V2.card = C.V2.card := rw'.trans (congrArg Finset.card P.marked)
  have exactSize : R.V.card = C.V.card+3+6*C.V2.card := rv.trans P.size
  have wle := Finset.card_le_card C.s2
  refine ⟨R,C.V.card,hn,by omega,by omega,by omega,?_⟩
  simpa [rd] using pw

theorem canonical_growing_degrees : SimultaneousGrowth :=
  sequence_of_certificates planted_certificates

/-- Direct finite form, with an arbitrary ambient-size lower bound. -/
theorem canonical_power_examples (α c : ℝ) (hα : α < 1) (hc : c < 1/10) (L : ℕ) :
    ∃ C : Canonical, L ≤ C.V.card ∧ c*(C.V.card:ℝ) ≤ C.V2.card ∧
      ∀ w ∈ C.V2, (C.V.card:ℝ)^α ≤ deg C.Q w := by
  obtain ⟨N,bd⟩ := OMA.GrowthEndpoint.additive_density hc
  obtain ⟨C,sz,frac,degree⟩ := all_powers planted_certificates α hα (max N L)
  exact ⟨C,(le_max_right _ _).trans sz,bd _ _ ((le_max_left _ _).trans sz) frac,
    fun w hw => degree.trans (by exact_mod_cast C.degree_le w hw)⟩

end FocusPlant

end

section

/- Exact power-threshold variant of the proposed repair of PR 50899.
Only the exponent of the degree requirement changes. -/
namespace FocusPlant
open EuclideanGeometry
open scoped Classical

def PowerSparsity (α : ℝ) : Prop :=
  ∀ c' δ : ℝ, 0 < c' → 0 < δ → ∃ N : ℕ,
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
          (∀ w ∈ W2', δ * (V.card : ℝ)^α ≤ (Q.filter (fun q => q.2.2.1 = w)).card) →
          (∀ w ∈ W2', w 0 ≠ 0 ∧ w 1 ≠ 0 ∧ w 0 + w 1 ≠ 1 ∧
            (∃ q ∈ Q, q.1 = (0 : ℝ²) ∧ q.2.2.1 = w) ∧
            (∃ q ∈ Q, q.1 = (EuclideanSpace.single 0 (1 : ℝ) : ℝ²) ∧ q.2.2.1 = w) ∧
            (∃ q ∈ Q, q.1 = (EuclideanSpace.single 1 (1 : ℝ) : ℝ²) ∧ q.2.2.1 = w)) →
          (W2'.card : ℝ) < c' * (V.card : ℝ)

theorem not_powerSparsity (α : ℝ) (ha : α < 1) : ¬ PowerSparsity α := by
  intro claim
  obtain ⟨N,cap⟩ := claim (1/11) 1 (by norm_num) (by norm_num)
  obtain ⟨C,sz,density,degBound⟩ := canonical_power_examples α (1/11) ha (by norm_num) N
  have small := cap C.V C.V0 C.V1 C.V2 C.V3 sz C.fiveFree C.s0 C.s1 C.s2 C.s3
    C.d01 C.d02 C.d03 C.d12 C.d13 C.d23 C.origin C.xaxis C.yaxis C.Q C.rows C.pairInj
    C.V2 (fun _ h => h) (fun w hw => by simpa [deg] using degBound w hw) C.common
  exact (not_lt_of_ge density) small

end FocusPlant

end

#print axioms FocusPlant.canonical_growing_degrees
#print axioms FocusPlant.not_powerSparsity
