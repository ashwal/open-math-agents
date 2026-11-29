import OMAReductions.R_Erdos101_erdos_101_R4_H2_R1_H2_R1

/-!
# Linear common neighborhoods for three canonical foci

Use a parabola containing the three canonical foci and all common neighbors.
Realize the complete bipartite graph between the foci and the neighbors by adding
two private points per spoke. Finite avoidance confines new four-point lines to
the prescribed spokes. The six coordinate-pair projections are injective.
-/

namespace ThreeFocus
open EuclideanGeometry
open scoped Classical
noncomputable section

abbrev Plane := EuclideanSpace ℝ (Fin 2)
abbrev Line := AffineSubspace ℝ Plane
def load (S : Finset Plane) (L : Line) := (S.filter (· ∈ L)).card
def proper (L : Line) := ∃ p q : Plane, p ≠ q ∧ L = line[ℝ,p,q]

lemma fresh (S : Finset Plane) {L : Line} (hL : proper L) :
    ∃ p ∈ L, p ∉ S ∧ ∀ a ∈ S, ∀ b ∈ S, a ≠ b → p ∈ line[ℝ,a,b] → line[ℝ,a,b] = L := by
  classical
  obtain ⟨x,y,hxy,rfl⟩ := hL
  let bad (a b : Plane) : Set Plane :=
    if line[ℝ,a,b] = line[ℝ,x,y] then ∅ else (line[ℝ,x,y] : Set Plane) ∩ line[ℝ,a,b]
  have fin (a b : Plane) : (bad a b).Finite := by
    unfold bad
    split_ifs with h
    · exact Set.finite_empty
    · apply Set.Subsingleton.finite
      intro p hp q hq
      by_contra hn
      exact h ((affineSpan_pair_eq_of_mem_of_mem_of_ne hp.2 hq.2 hn).symm.trans
        (affineSpan_pair_eq_of_mem_of_mem_of_ne hp.1 hq.1 hn))
  let B : Set Plane := (S : Set Plane) ∪ ⋃ a ∈ (S : Set Plane), ⋃ b ∈ (S : Set Plane), bad a b
  have hB : B.Finite :=
    S.finite_toSet.union (S.finite_toSet.biUnion (fun a _ => S.finite_toSet.biUnion (fun b _ => fin a b)))
  have inf : (line[ℝ,x,y] : Set Plane).Infinite := by
    apply (Set.infinite_range_of_injective (AffineMap.lineMap_injective ℝ hxy)).mono
    rintro p ⟨t,rfl⟩
    exact mem_affineSpan_pair_iff_exists_lineMap_eq.mpr ⟨t,rfl⟩
  obtain ⟨p,hp,hpB⟩ := inf.exists_notMem_finite hB
  refine ⟨p,hp,(fun h => hpB (Or.inl h)),?_⟩
  intro a ha b hb _ hline
  by_contra hn
  apply hpB
  right
  exact Set.mem_iUnion₂.mpr ⟨a,ha,Set.mem_iUnion₂.mpr ⟨b,hb,by simp [bad,hn,hp,hline]⟩⟩

lemma insert_load_other (S : Finset Plane) {L M : Line} {p : Plane} (hM : proper M)
    (hML : M ≠ L)
    (avoid : ∀ a ∈ S, ∀ b ∈ S, a ≠ b → p ∈ line[ℝ,a,b] → line[ℝ,a,b] = L) :
    load (insert p S) M ≤ max 2 (load S M) := by
  classical
  by_cases hp : p ∈ M
  · have small : load S M ≤ 1 := by
      by_contra! h
      obtain ⟨a,ha,b,hb,hab⟩ := Finset.one_lt_card.mp h
      obtain ⟨aS,am⟩ := Finset.mem_filter.mp ha
      obtain ⟨bS,bm⟩ := Finset.mem_filter.mp hb
      obtain ⟨x,y,_,rfl⟩ := hM
      have eq := affineSpan_pair_eq_of_mem_of_mem_of_ne am bm hab
      exact hML (eq ▸ avoid a aS b bS hab (eq.symm ▸ hp))
    unfold load at *
    rw [Finset.filter_insert, if_pos hp]
    exact (Finset.card_insert_le _ _).trans (by omega)
  · simp [load,Finset.filter_insert,hp]

/-- Every inserted point is fresh and private. The maximum load on each geometric
line increases only by the number of slots prescribed on that specific line. -/
theorem pack {I : Type*} (base : Finset Plane) (L : I → Line) (J : Finset I)
    (hb : ∀ M, proper M → load base M ≤ 2) (properL : ∀ i, proper (L i)) :
    ∃ f : I → Plane, Set.InjOn f (J : Set I) ∧
      (∀ i ∈ J, f i ∈ L i ∧ f i ∉ base) ∧
      ∀ M, proper M → load (base ∪ J.image f) M ≤ 2 + (J.filter (fun i => L i = M)).card := by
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
        exact (insert_load_other S hM (Ne.symm h) avoid).trans (max_le (by omega) (bound M hM))

end
end ThreeFocus

namespace ThreeFocus
open EuclideanGeometry
open scoped Classical
noncomputable section

def P (i : ℕ) : Plane := WithLp.toLp 2 ![2*(i:ℝ)-(i:ℝ)^2,((i:ℝ)^2-(i:ℝ))/2]
lemma pinj : Function.Injective P := by
  intro i j h
  have hx := congrArg (fun p : Plane => p 0) h
  have hy := congrArg (fun p : Plane => p 1) h
  change 2*(i:ℝ)-(i:ℝ)^2 = 2*(j:ℝ)-(j:ℝ)^2 at hx
  change ((i:ℝ)^2-(i:ℝ))/2 = ((j:ℝ)^2-(j:ℝ))/2 at hy
  exact_mod_cast (show (i:ℝ)=j by linarith)
lemma p_zero : P 0 = (0 : Plane) := by ext i; fin_cases i <;> norm_num [P]
lemma p_one : P 1 = EuclideanSpace.single 0 (1 : ℝ) := by ext i; fin_cases i <;> norm_num [P]
lemma p_two : P 2 = EuclideanSpace.single 1 (1 : ℝ) := by ext i; fin_cases i <;> norm_num [P]
def det (p q r : Plane) := (q 0-p 0)*(r 1-p 1)-(q 1-p 1)*(r 0-p 0)
lemma det_zero {p q r : Plane} (h : r ∈ line[ℝ,p,q]) : det p q r = 0 := by
  obtain ⟨t,rfl⟩ := mem_affineSpan_pair_iff_exists_lineMap_eq.mp h
  simp [det,AffineMap.lineMap_apply_module,PiLp.add_apply,PiLp.smul_apply]
  ring
lemma param_on {a b c : ℕ} (h : P c ∈ line[ℝ,P a,P b]) : a=b ∨ a=c ∨ b=c := by
  have hx := det_zero h
  have formula : det (P a) (P b) (P c) = ((b:ℝ)-a)*(c-a)*(c-b)/2 := by
    simp [det,P]; ring
  rw [formula] at hx
  have z : ((b:ℝ)-a)*(c-a)*(c-b)=0 := by linarith
  rcases mul_eq_zero.mp z with z | z
  · rcases mul_eq_zero.mp z with z | z
    · left; exact_mod_cast (sub_eq_zero.mp z).symm
    · right; left; exact_mod_cast (sub_eq_zero.mp z).symm
  · right; right; exact_mod_cast (sub_eq_zero.mp z).symm

lemma base_load (s : Finset ℕ) (M : Line) (hp : proper M) : load (s.image P) M ≤ 2 := by
  classical
  by_contra! h
  obtain ⟨a,b,c,ha,hb,hc,hab,hac,hbc⟩ := Finset.two_lt_card_iff.mp h
  obtain ⟨as,am⟩ := Finset.mem_filter.mp ha
  obtain ⟨bs,bm⟩ := Finset.mem_filter.mp hb
  obtain ⟨cs,cm⟩ := Finset.mem_filter.mp hc
  obtain ⟨i,_,rfl⟩ := Finset.mem_image.mp as
  obtain ⟨j,_,rfl⟩ := Finset.mem_image.mp bs
  obtain ⟨k,_,rfl⟩ := Finset.mem_image.mp cs
  obtain ⟨p,q,_,rfl⟩ := hp
  have eq := affineSpan_pair_eq_of_mem_of_mem_of_ne am bm hab
  rcases param_on (eq.symm ▸ cm) with h | h | h <;> subst_vars <;> contradiction

abbrev Row (n : ℕ) := Fin 3 × Fin n
def A {n : ℕ} (r : Row n) := P r.1.val
def W {n : ℕ} (r : Row n) := P (r.2.val+3)
def spoke {n : ℕ} (r : Row n) := line[ℝ,A r,W r]
lemma aw_ne {n} (r : Row n) : A r ≠ W r := by
  intro h
  have hx := pinj h
  change r.1.val = r.2.val+3 at hx
  omega
lemma spoke_proper {n} (r : Row n) : proper (spoke r) := ⟨_,_,aw_ne r,rfl⟩
lemma spoke_inj {n} : Function.Injective (spoke (n:=n)) := by
  intro r s h
  have ha : A s ∈ spoke r := h ▸ left_mem_affineSpan_pair ℝ _ _
  have hw : W s ∈ spoke r := h ▸ right_mem_affineSpan_pair ℝ _ _
  have ha' := param_on ha
  have hw' := param_on hw
  apply Prod.ext <;> apply Fin.ext <;> omega

lemma noncol_of_load {S : Finset Plane} (bound : ∀ M, proper M → load S M ≤ 4) :
    NonCollinearFor 5 (S : Set Plane) := by
  classical
  intro Z hZ fin card col
  have c : fin.toFinset.card = 5 := by rw [← Set.ncard_coe_finset,fin.coe_toFinset]; exact card
  obtain ⟨a,ha,b,hb,hab⟩ := Finset.one_lt_card.mp (show 1 < fin.toFinset.card by omega)
  let M := line[ℝ,a,b]
  have hM : proper M := ⟨a,b,hab,rfl⟩
  have sub : fin.toFinset ⊆ S.filter (· ∈ M) := by
    intro x hx
    have hz := fin.mem_toFinset.mp hx
    exact Finset.mem_filter.mpr ⟨hZ hz,col.mem_affineSpan_of_mem_of_ne
      (fin.mem_toFinset.mp ha) (fin.mem_toFinset.mp hb) hz hab⟩
  have le := Finset.card_le_card sub
  have bound' := bound M hM
  change (S.filter (· ∈ M)).card ≤ 4 at bound'
  omega

lemma four_line {S : Finset Plane} {a b u v : Plane}
    (ha : a ∈ S) (hb : b ∈ S) (hu : u ∈ S) (hv : v ∈ S)
    (hab : a ≠ b) (hau : a ≠ u) (hav : a ≠ v) (hbu : b ≠ u) (hbv : b ≠ v) (huv : u ≠ v)
    (h1 : u ∈ line[ℝ,a,b]) (h2 : v ∈ line[ℝ,a,b]) (cap : load S (line[ℝ,a,b]) ≤ 4) :
    line[ℝ,a,b] ∈ linesWithPointsFor 4 (S : Set Plane) := by
  classical
  refine ⟨⟨a,ha,b,hb,hab,rfl⟩,?_⟩
  let M := line[ℝ,a,b]
  have eq : (M : Set Plane) ∩ (S : Set Plane) = (S.filter (· ∈ M) : Finset Plane) := by
    ext x; simp [and_comm]
  change ((M : Set Plane) ∩ (S : Set Plane)).ncard = 4
  rw [eq,Set.ncard_coe_finset]
  apply Nat.le_antisymm cap
  have sub : ({a,b,u,v} : Finset Plane) ⊆ S.filter (· ∈ M) := by
    intro x hx
    simp only [Finset.mem_insert,Finset.mem_singleton] at hx
    rcases hx with rfl | rfl | rfl | rfl
    · exact Finset.mem_filter.mpr ⟨ha,left_mem_affineSpan_pair _ _ _⟩
    · exact Finset.mem_filter.mpr ⟨hb,right_mem_affineSpan_pair _ _ _⟩
    · exact Finset.mem_filter.mpr ⟨hu,h1⟩
    · exact Finset.mem_filter.mpr ⟨hv,h2⟩
  change 4 ≤ (S.filter (· ∈ M)).card
  simpa [hab,hau,hav,hbu,hbv,huv] using Finset.card_le_card sub

end
end ThreeFocus

namespace ThreeFocus
open EuclideanGeometry
open scoped Classical
noncomputable section

theorem refute : ¬ OMA.R_Erdos101_erdos_101_R4_H2_R1_H2_R1.H2 := by
  classical
  intro h
  obtain ⟨N,claim⟩ := h (1/10) (by norm_num)
  let n := N+1
  let f0 (i : Fin 3) := P i.val
  let w0 (i : Fin n) := P (i.val+3)
  let V0 := Finset.univ.image f0
  let V2 := Finset.univ.image w0
  let base := (Finset.range (n+3)).image P
  let slot (s : Row n × Bool) := spoke s.1
  obtain ⟨f,inj,valid,bound⟩ := pack base slot Finset.univ (base_load _) (fun s => spoke_proper s.1)
  have inj' : Function.Injective f := by simpa [Set.injOn_univ] using inj
  have point (r : Row n) (b : Bool) := valid (r,b) (Finset.mem_univ _)
  let aux (b : Bool) (r : Row n) := f (r,b)
  let V1 := Finset.univ.image (aux false)
  let V3 := Finset.univ.image (aux true)
  let V := base ∪ Finset.univ.image f
  have baseV : base ⊆ V := Finset.subset_union_left
  have fbase (i : Fin 3) : f0 i ∈ base :=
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
    change j.val+3 = i.val at eq'
    omega
  have d13 : Disjoint V1 V3 := by
    apply Finset.disjoint_left.mpr
    intro x h₁ h₂
    obtain ⟨i,_,rfl⟩ := Finset.mem_image.mp h₁
    obtain ⟨j,_,eq⟩ := Finset.mem_image.mp h₂
    have eq' := congrArg Prod.snd (inj' eq)
    contradiction
  have slots (M : Line) : ((Finset.univ : Finset (Row n × Bool)).filter (fun s => slot s = M)).card ≤ 2 := by
    let J := (Finset.univ : Finset (Row n × Bool)).filter (fun s => slot s = M)
    change J.card ≤ 2
    have binj : Set.InjOn (Prod.snd : Row n × Bool → Bool) (J : Set (Row n × Bool)) := by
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
  have Vbig : N ≤ V.card := by
    have le := Finset.card_le_card (s2.trans baseV)
    rw [wcard] at le
    dsimp [n] at le
    omega
  have Vsmall : V.card ≤ n+3+6*n := by
    have bcard : base.card ≤ n+3 := by simpa [base] using (Finset.card_image_le (f:=P) (s:=Finset.range (n+3)))
    have auxcard : (Finset.univ.image f).card ≤ 6*n := by
      have auxle := Finset.card_image_le (f:=f) (s:=Finset.univ)
      simpa [Row,Nat.mul_comm,Nat.mul_left_comm,Nat.mul_assoc] using auxle
    exact (Finset.card_union_le _ _).trans (Nat.add_le_add bcard auxcard)
  let q (r : Row n) : Plane × Plane × Plane × Plane := (A r,aux false r,W r,aux true r)
  let Q := Finset.univ.image q
  have lift (r : Row n) : q r ∈ Q := Finset.mem_image_of_mem _ (Finset.mem_univ _)
  have qi (b : Bool) : Function.Injective (aux b) := fun _ _ h => congrArg Prod.fst (inj' h)
  have qprop (r : Row n) :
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
  have si (i : Fin 3) : f0 i ∈ V0 := Finset.mem_image_of_mem _ (Finset.mem_univ _)
  have c0 : (0 : Plane) ∈ V0 := p_zero ▸ si 0
  have c1 : (EuclideanSpace.single 0 (1 : ℝ) : Plane) ∈ V0 := p_one ▸ si 1
  have c2 : (EuclideanSpace.single 1 (1 : ℝ) : Plane) ∈ V0 := p_two ▸ si 2
  specialize claim V V0 V1 V2 V3 Vbig (noncol_of_load cap) (s0.trans baseV) (saux false)
    (s2.trans baseV) (saux true) ((dbase false).mono_left s0) d02 ((dbase true).mono_left s0)
    ((dbase false).mono_left s2).symm d13 ((dbase true).mono_left s2) c0 c1 c2 Q
  have weak := claim (by
    intro x hx
    obtain ⟨r,_,rfl⟩ := Finset.mem_image.mp hx
    exact qprop r) (by
    intro x hx y hy eq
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
    · exact qi true h.2) V2 Finset.Subset.rfl (by
    intro w hw
    obtain ⟨j,_,rfl⟩ := Finset.mem_image.mp hw
    have t : (3:ℝ) ≤ (j.val+3 : ℕ) := by exact_mod_cast (show 3 ≤ j.val+3 by omega)
    have off : w0 j 0 ≠ 0 ∧ w0 j 1 ≠ 0 ∧ w0 j 0 + w0 j 1 ≠ 1 := by
      change 2*((j.val+3 : ℕ):ℝ)-((j.val+3 : ℕ):ℝ)^2 ≠ 0 ∧
        (((j.val+3 : ℕ):ℝ)^2-((j.val+3 : ℕ):ℝ))/2 ≠ 0 ∧ _
      change _ ∧ _ ∧ 2*((j.val+3 : ℕ):ℝ)-((j.val+3 : ℕ):ℝ)^2+
        (((j.val+3 : ℕ):ℝ)^2-((j.val+3 : ℕ):ℝ))/2 ≠ 1
      have aux := mul_nonneg (sub_nonneg.mpr t) (show (0:ℝ) ≤ ((j.val+3 : ℕ):ℝ) by positivity)
      refine ⟨?_,?_,?_⟩ <;> intro hh <;> nlinarith only [hh,t,aux]
    exact ⟨off.1,off.2.1,off.2.2,⟨q (0,j),lift _,p_zero,rfl⟩,
      ⟨q (1,j),lift _,p_one,rfl⟩,⟨q (2,j),lift _,p_two,rfl⟩⟩)
  rw [wcard] at weak
  have hreal : (V.card : ℝ) ≤ n+3+6*(n:ℝ) := by exact_mod_cast Vsmall
  have hn : (1:ℝ) ≤ n := by exact_mod_cast (show 1 ≤ n by dsimp [n]; omega)
  linarith
end
end ThreeFocus
#print axioms ThreeFocus.refute
