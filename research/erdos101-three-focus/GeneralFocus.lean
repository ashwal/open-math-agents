import ThreeFocusRefutation

/-! Every finite complete bipartite focus-neighbor graph has a five-free planar
rainbow realization with two private points per edge and exact vertex degrees. -/
namespace ManyFocus
open EuclideanGeometry ThreeFocus
open scoped Classical
noncomputable section

abbrev Row (k n : ℕ) := Fin k × Fin n
abbrev Quad := Plane × Plane × Plane × Plane
def A {k n : ℕ} (r : Row k n) := P r.1.val
def W {k n : ℕ} (r : Row k n) := P (r.2.val+k)
def spoke {k n : ℕ} (r : Row k n) := line[ℝ,A r,W r]
lemma aw_ne {k n} (r : Row k n) : A r ≠ W r := by
  intro h
  have hx := pinj h
  change r.1.val = r.2.val+k at hx
  omega
lemma spoke_proper {k n} (r : Row k n) : proper (spoke r) := ⟨_,_,aw_ne r,rfl⟩
lemma spoke_inj {k n} : Function.Injective (spoke (k:=k) (n:=n)) := by
  intro r s h
  have ha : A s ∈ spoke r := h ▸ left_mem_affineSpan_pair ℝ _ _
  have hw : W s ∈ spoke r := h ▸ right_mem_affineSpan_pair ℝ _ _
  have ha' := param_on ha
  have hw' := param_on hw
  apply Prod.ext <;> apply Fin.ext <;> omega

structure System (k n : ℕ) where
  V : Finset Plane
  V0 : Finset Plane
  V1 : Finset Plane
  V2 : Finset Plane
  V3 : Finset Plane
  Q : Finset Quad
  cardV : V.card = k+(2*k+1)*n
  card0 : V0.card = k
  card1 : V1.card = k*n
  card2 : V2.card = n
  card3 : V3.card = k*n
  cardQ : Q.card = k*n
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
  rows : ∀ q ∈ Q, q.1 ∈ V0 ∧ q.2.1 ∈ V1 ∧ q.2.2.1 ∈ V2 ∧ q.2.2.2 ∈ V3 ∧
    line[ℝ,q.1,q.2.1] ∈ linesWithPointsFor 4 (V : Set Plane) ∧
    q.2.2.1 ∈ line[ℝ,q.1,q.2.1] ∧ q.2.2.2 ∈ line[ℝ,q.1,q.2.1]
  pairInj : ∀ q ∈ Q, ∀ r ∈ Q, (q.1 = r.1 ∧ q.2.1 = r.2.1) ∨
    (q.1 = r.1 ∧ q.2.2.1 = r.2.2.1) ∨ (q.1 = r.1 ∧ q.2.2.2 = r.2.2.2) ∨
    (q.2.1 = r.2.1 ∧ q.2.2.1 = r.2.2.1) ∨ (q.2.1 = r.2.1 ∧ q.2.2.2 = r.2.2.2) ∨
    (q.2.2.1 = r.2.2.1 ∧ q.2.2.2 = r.2.2.2) → q = r
  private1 : ∀ q ∈ Q, ∀ r ∈ Q, q.2.1 = r.2.1 → q = r
  private3 : ∀ q ∈ Q, ∀ r ∈ Q, q.2.2.2 = r.2.2.2 → q = r
  complete : ∀ a ∈ V0, ∀ w ∈ V2, ∃ q ∈ Q, q.1 = a ∧ q.2.2.1 = w
  degree : ∀ w ∈ V2, (Q.filter (fun q => q.2.2.1 = w)).card = k
  triangle : 3 ≤ k → (0 : Plane) ∈ V0 ∧
    (EuclideanSpace.single 0 (1 : ℝ) : Plane) ∈ V0 ∧
    (EuclideanSpace.single 1 (1 : ℝ) : Plane) ∈ V0
  off : 3 ≤ k → ∀ w ∈ V2, w 0 ≠ 0 ∧ w 1 ≠ 0 ∧ w 0 + w 1 ≠ 1

theorem complete_bipartite (k n : ℕ) : Nonempty (System k n) := by
  classical
  let f0 (i : Fin k) := P i.val
  let w0 (i : Fin n) := P (i.val+k)
  let V0 := Finset.univ.image f0
  let V2 := Finset.univ.image w0
  let base := (Finset.range (n+k)).image P
  let slot (s : Row k n × Bool) := spoke s.1
  obtain ⟨f,inj,valid,bound⟩ := pack base slot Finset.univ (base_load _) (fun s => spoke_proper s.1)
  have inj' : Function.Injective f := by simpa [Set.injOn_univ] using inj
  have point (r : Row k n) (b : Bool) := valid (r,b) (Finset.mem_univ _)
  let aux (b : Bool) (r : Row k n) := f (r,b)
  let V1 := Finset.univ.image (aux false)
  let V3 := Finset.univ.image (aux true)
  let V := base ∪ Finset.univ.image f
  have baseV : base ⊆ V := Finset.subset_union_left
  have fbase (i : Fin k) : f0 i ∈ base :=
    Finset.mem_image_of_mem _ (Finset.mem_range.mpr (by omega))
  have wbase (i : Fin n) : w0 i ∈ base :=
    Finset.mem_image_of_mem _ (Finset.mem_range.mpr (by omega))
  have s0 : V0 ⊆ base := by rintro x hx; obtain ⟨i,_,rfl⟩ := Finset.mem_image.mp hx; exact fbase i
  have s2 : V2 ⊆ base := by rintro x hx; obtain ⟨i,_,rfl⟩ := Finset.mem_image.mp hx; exact wbase i
  have saux (b : Bool) : Finset.univ.image (aux b) ⊆ V := by
    intro x hx
    obtain ⟨i,_,rfl⟩ := Finset.mem_image.mp hx
    exact Finset.mem_union_right _ (Finset.mem_image_of_mem f (Finset.mem_univ _))
  have dbase (b : Bool) : Disjoint base (Finset.univ.image (aux b)) := by
    apply Finset.disjoint_left.mpr
    intro x hb hx
    obtain ⟨i,_,rfl⟩ := Finset.mem_image.mp hx
    exact (point i b).2 hb
  have d02 : Disjoint V0 V2 := by
    apply Finset.disjoint_left.mpr
    intro x h₁ h₂
    obtain ⟨i,_,rfl⟩ := Finset.mem_image.mp h₁
    obtain ⟨j,_,eq⟩ := Finset.mem_image.mp h₂
    have eq' := pinj eq
    change j.val+k = i.val at eq'
    omega
  have d13 : Disjoint V1 V3 := by
    apply Finset.disjoint_left.mpr
    intro x h₁ h₂
    obtain ⟨i,_,rfl⟩ := Finset.mem_image.mp h₁
    obtain ⟨j,_,eq⟩ := Finset.mem_image.mp h₂
    have eq' := congrArg Prod.snd (inj' eq)
    contradiction
  have slots (M : Line) : ((Finset.univ : Finset (Row k n × Bool)).filter (fun s => slot s = M)).card ≤ 2 := by
    let J := (Finset.univ : Finset (Row k n × Bool)).filter (fun s => slot s = M)
    change J.card ≤ 2
    have binj : Set.InjOn (Prod.snd : Row k n × Bool → Bool) (J : Set (Row k n × Bool)) := by
      intro p hp q hq eq
      apply Prod.ext _ eq
      exact spoke_inj ((Finset.mem_filter.mp hp).2.trans (Finset.mem_filter.mp hq).2.symm)
    rw [← Finset.card_image_of_injOn binj]
    simpa using (Finset.card_le_univ (J.image Prod.snd))
  have cap (M : Line) (hM : proper M) : load V M ≤ 4 := by
    have hle := bound M hM
    exact hle.trans (by have := slots M; omega)
  have wp_inj : Function.Injective w0 := by
    intro x y eq
    apply Fin.ext
    exact Nat.add_right_cancel (pinj eq)
  have wcard : V2.card = n := by simp [V2,Finset.card_image_of_injective _ wp_inj]
  let q (r : Row k n) : Plane × Plane × Plane × Plane := (A r,aux false r,W r,aux true r)
  let Q := Finset.univ.image q
  have lift (r : Row k n) : q r ∈ Q := Finset.mem_image_of_mem _ (Finset.mem_univ _)
  have qi (b : Bool) : Function.Injective (aux b) := fun _ _ h => congrArg Prod.fst (inj' h)
  have qprop (r : Row k n) :
      (q r).1 ∈ V0 ∧ (q r).2.1 ∈ V1 ∧ (q r).2.2.1 ∈ V2 ∧ (q r).2.2.2 ∈ V3 ∧
      line[ℝ,(q r).1,(q r).2.1] ∈ linesWithPointsFor 4 (V : Set Plane) ∧
      (q r).2.2.1 ∈ line[ℝ,(q r).1,(q r).2.1] ∧ (q r).2.2.2 ∈ line[ℝ,(q r).1,(q r).2.1] := by
    have a0 : A r ∈ V0 := Finset.mem_image_of_mem f0 (Finset.mem_univ r.1)
    have u1 : aux false r ∈ V1 := Finset.mem_image_of_mem _ (Finset.mem_univ _)
    have w2 : W r ∈ V2 := Finset.mem_image_of_mem w0 (Finset.mem_univ r.2)
    have v3 : aux true r ∈ V3 := Finset.mem_image_of_mem _ (Finset.mem_univ _)
    have hu : aux false r ∈ spoke r := (point r false).1
    have hv : aux true r ∈ spoke r := (point r true).1
    have hau : A r ≠ aux false r := fun h => (point r false).2 (show aux false r ∈ base from h ▸ s0 a0)
    have hav : A r ≠ aux true r := fun h => (point r true).2 (show aux true r ∈ base from h ▸ s0 a0)
    have hwu : W r ≠ aux false r := fun h => (point r false).2 (show aux false r ∈ base from h ▸ s2 w2)
    have hwv : W r ≠ aux true r := fun h => (point r true).2 (show aux true r ∈ base from h ▸ s2 w2)
    have huv : aux false r ≠ aux true r := fun h => Finset.disjoint_left.mp d13 u1 (h.symm ▸ v3)
    have eq : line[ℝ,A r,aux false r] = spoke r :=
      affineSpan_pair_eq_of_mem_of_mem_of_ne (left_mem_affineSpan_pair _ _ _) hu hau
    refine ⟨a0,u1,w2,v3,?_,?_,?_⟩
    · change line[ℝ,A r,aux false r] ∈ _
      rw [eq]
      exact four_line (baseV (s0 a0)) (baseV (s2 w2)) (saux false u1) (saux true v3)
        (aw_ne r) hau hav hwu hwv huv hu hv (cap _ (spoke_proper r))
    · change W r ∈ line[ℝ,A r,aux false r]
      rw [eq]; exact right_mem_affineSpan_pair _ _ _
    · change aux true r ∈ line[ℝ,A r,aux false r]; rwa [eq]
  have si (i : Fin k) : f0 i ∈ V0 := Finset.mem_image_of_mem _ (Finset.mem_univ _)
  have qinj : Function.Injective q :=
    fun _ _ h => qi false (congrArg (fun v : Quad => v.2.1) h)
  have db : Disjoint base (Finset.univ.image f) := by
    apply Finset.disjoint_left.mpr
    intro x hb hx
    obtain ⟨s,_,rfl⟩ := Finset.mem_image.mp hx
    exact (valid s (Finset.mem_univ _)).2 hb
  have bc : base.card = n+k := by simp [base,Finset.card_image_of_injective _ pinj]
  have size : V.card = k+(2*k+1)*n := by
    rw [show V = base ∪ Finset.univ.image f from rfl, Finset.card_union_of_disjoint db,bc,
      Finset.card_image_of_injective _ inj']
    simp [Row]; ring
  have cz (b : Bool) : (Finset.univ.image (aux b)).card = k*n := by
    simp [Finset.card_image_of_injective _ (qi b),Row]
  have fix : Function.Injective f0 := fun _ _ eq => Fin.ext (pinj eq)
  refine ⟨⟨V,V0,V1,V2,V3,Q,size,by simp [V0,Finset.card_image_of_injective _ fix],cz false,
    wcard,cz true,by simp [Q,Row,Finset.card_image_of_injective _ qinj],noncol_of_load cap,
    s0.trans baseV,saux false,s2.trans baseV,saux true,(dbase false).mono_left s0,
    d02,(dbase true).mono_left s0,((dbase false).mono_left s2).symm,d13,
    (dbase true).mono_left s2,?_,?_,?_,?_,?_,?_,?_,?_⟩⟩
  · intro x hx
    obtain ⟨r,_,rfl⟩ := Finset.mem_image.mp hx
    exact qprop r
  · intro x hx y hy eq
    obtain ⟨r,_,rfl⟩ := Finset.mem_image.mp hx
    obtain ⟨s,_,rfl⟩ := Finset.mem_image.mp hy
    apply congrArg q
    rcases eq with h | h | h | h | h | h
    · exact qi false h.2
    · apply Prod.ext <;> apply Fin.ext
      · exact pinj h.1
      · exact Nat.add_right_cancel (pinj h.2)
    · exact qi true h.2
    · exact qi false h.1
    · exact qi false h.1
    · exact qi true h.2
  · intro x hx y hy eq
    obtain ⟨r,_,rfl⟩ := Finset.mem_image.mp hx
    obtain ⟨s,_,rfl⟩ := Finset.mem_image.mp hy
    exact congrArg q (qi false eq)
  · intro x hx y hy eq
    obtain ⟨r,_,rfl⟩ := Finset.mem_image.mp hx
    obtain ⟨s,_,rfl⟩ := Finset.mem_image.mp hy
    exact congrArg q (qi true eq)
  · intro x hx w hw
    obtain ⟨i,_,rfl⟩ := Finset.mem_image.mp hx
    obtain ⟨j,_,rfl⟩ := Finset.mem_image.mp hw
    exact ⟨q (i,j),lift _,rfl,rfl⟩
  · intro w hw
    obtain ⟨j,_,rfl⟩ := Finset.mem_image.mp hw
    rw [show Q = Finset.univ.image q from rfl, Finset.filter_image,Finset.card_image_of_injective _ qinj]
    have fiber : (Finset.univ.filter (fun r : Row k n => (q r).2.2.1 = w0 j)) =
        (Finset.univ : Finset (Fin k)).image (fun i => (i,j)) := by
      ext ⟨i,j'⟩
      simp only [Finset.mem_filter,Finset.mem_univ,true_and,Finset.mem_image,Prod.mk.injEq]
      change w0 j' = w0 j ↔ ∃ a, a = i ∧ j = j'
      simp [wp_inj.eq_iff,eq_comm]
    rw [fiber,Finset.card_image_of_injective _ (fun _ _ h => (Prod.mk.inj h).1)]
    simp
  · intro hk
    let i0 : Fin k := ⟨0,by omega⟩
    let i1 : Fin k := ⟨1,by omega⟩
    let i2 : Fin k := ⟨2,by omega⟩
    exact ⟨p_zero ▸ si i0,p_one ▸ si i1,p_two ▸ si i2⟩
  · intro hk w hw
    obtain ⟨j,_,rfl⟩ := Finset.mem_image.mp hw
    have t : (3:ℝ) ≤ (j.val+k : ℕ) := by exact_mod_cast (show 3 ≤ j.val+k by omega)
    let z : ℝ := (j.val+k : ℕ)
    change 2*z-z^2 ≠ 0 ∧ (z^2-z)/2 ≠ 0 ∧ 2*z-z^2+(z^2-z)/2 ≠ 1
    change 3 ≤ z at t
    have aux := mul_nonneg (sub_nonneg.mpr t) (show (0:ℝ) ≤ z by linarith)
    refine ⟨?_,?_,?_⟩ <;> intro hh <;> nlinarith only [hh,t,aux]
end
end ManyFocus
#print axioms ManyFocus.complete_bipartite
