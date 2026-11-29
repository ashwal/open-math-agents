import FormalConjectures.ErdosProblems.«1159»

/-! A blocking four-arc in any plane of order thirteen has between 23 and 34 points. -/


namespace BlockingFour
open Configuration ProjectivePlane Finset
open scoped Classical
noncomputable section
variable {P L : Type*} [Membership P L] [Fintype P] [Fintype L] [ProjectivePlane P L]

def sec (S : Finset P) (l : L) := (S.filter fun p => p ∈ l).card
def pen (p : P) : Finset L := univ.filter (fun l => p ∈ l)
def pts (l : L) : Finset P := univ.filter (fun p => p ∈ l)
lemma cpen (p : P) : (pen p : Finset L).card = order P L + 1 := by
  classical
  convert lineCount_eq L p using 1
  simp [pen,lineCount,Nat.card_eq_fintype_card,Fintype.card_subtype]
lemma cpts (l : L) : (pts l : Finset P).card = order P L + 1 := by
  classical
  convert pointCount_eq P l using 1
  simp [pts,pointCount,Nat.card_eq_fintype_card,Fintype.card_subtype]

lemma common_card {p x : P} (h : p ≠ x) :
    ((pen p : Finset L).filter (fun l => x ∈ l)).card = 1 := by
  classical
  obtain ⟨m,hm,unique⟩ := HasLines.existsUnique_line P L p x h
  rw [Finset.card_eq_one]
  refine ⟨m,?_⟩
  ext l
  simp only [pen,mem_filter,mem_univ,true_and,mem_singleton]
  exact ⟨unique _,fun eq => eq ▸ hm⟩

lemma incidence_sum (S : Finset P) (J : Finset L) (f : L → ℕ) :
    ∑ p ∈ S, ∑ l ∈ J, (if p ∈ l then f l else 0) =
      ∑ l ∈ J, sec S l * f l := by
  classical
  rw [Finset.sum_comm]
  apply Finset.sum_congr rfl
  intro l _
  rw [← Finset.sum_filter]
  simp [sec]

lemma pencil_sum (S : Finset P) (p : P) :
    ∑ l ∈ (pen p : Finset L), sec S l = S.card + (if p ∈ S then order P L else 0) := by
  classical
  have e := incidence_sum S (pen p : Finset L) (fun _ => 1)
  simp only [Nat.mul_one,← Finset.card_filter] at e
  rw [← e]
  have one (x : P) : ((pen p : Finset L).filter (fun l => x ∈ l)).card =
      1 + (if x=p then order P L else 0) := by
    by_cases hx : x=p
    · subst x
      have same : ((pen p : Finset L).filter (fun l => p ∈ l)) = pen p := by ext l; simp [pen]
      simp [same,cpen,Nat.add_comm]
    · simp [hx,common_card (L:=L) (Ne.symm hx)]
  simp_rw [one]
  simp [Finset.sum_add_distrib]

lemma moments (S : Finset P) :
    (∑ l : L, sec S l) = S.card * (order P L + 1) ∧
    (∑ l : L, (sec S l)^2) = S.card*(S.card + order P L) := by
  classical
  have a := incidence_sum S (univ : Finset L) (fun _ => 1)
  simp only [← Finset.card_filter,Nat.mul_one] at a
  change (∑ p ∈ S, (pen p : Finset L).card) = _ at a
  simp only [cpen,sum_const,smul_eq_mul] at a
  have b := incidence_sum S (univ : Finset L) (sec S)
  have pencil (p : P) : ∑ l : L, (if p ∈ l then sec S l else 0) =
      ∑ l ∈ (pen p : Finset L), sec S l := by rw [pen,Finset.sum_filter]
  simp_rw [pencil,pencil_sum] at b
  have e : (∑ x ∈ S, (S.card + if x ∈ S then order P L else 0)) = ∑ _ ∈ S, (S.card + order P L) :=
    Finset.sum_congr rfl (fun x hx => by rw [if_pos hx])
  rw [e,sum_const,smul_eq_mul] at b
  exact ⟨a.symm,by simpa [sq] using b.symm⟩

def defects (S : Finset P) : Finset L := univ.filter (fun l => sec S l = 2 ∨ sec S l = 3)

lemma defect_identity (S : Finset P) (lo : ∀ l : L, 1 ≤ sec S l) (hi : ∀ l : L, sec S l ≤ 4) :
    (2*(S.card:ℤ)-4*(order P L:ℤ)-5)^2 + 8*((defects S : Finset L).card:ℤ) = 24*(order P L:ℤ)+9 := by
  classical
  obtain ⟨a,b⟩ := moments (L:=L) S
  have a' : ∑ l : L, (sec S l:ℤ) = (S.card:ℤ)*((order P L:ℤ)+1) := by exact_mod_cast a
  have b' : ∑ l : L, (sec S l:ℤ)^2 = (S.card:ℤ)*((S.card:ℤ)+(order P L:ℤ)) := by exact_mod_cast b
  have f (l : L) : (sec S l:ℤ)^2 + 4 + 2*(if sec S l=2 ∨ sec S l=3 then 1 else 0) =
      5*(sec S l:ℤ) := by
    have h := lo l; have H := hi l
    interval_cases e : sec S l <;> norm_num
  have sum := Finset.sum_congr (s₁:=(univ : Finset L)) rfl (fun l _ => f l)
  simp only [sum_add_distrib,← Finset.mul_sum,sum_const,card_univ,nsmul_eq_mul,a',b'] at sum
  have c : (∑ l : L, (if sec S l=2 ∨ sec S l=3 then (1:ℤ) else 0)) =
      ((defects S : Finset L).card : ℤ) := by rw [← Finset.sum_filter]; simp [defects]
  rw [c,card_lines P L] at sum
  push_cast at sum
  nlinarith

lemma tangent_exists (S : Finset P) (hq : 5 ≤ order P L)
    (lo : ∀ l : L, 1 ≤ sec S l) (hi : ∀ l : L, sec S l ≤ 4) : ∃ l : L, sec S l = 1 := by
  classical
  by_contra! hn
  obtain ⟨a,b⟩ := moments (L:=L) S
  have a' : ∑ l : L, (sec S l:ℤ) = (S.card:ℤ)*((order P L:ℤ)+1) := by exact_mod_cast a
  have b' : ∑ l : L, (sec S l:ℤ)^2 = (S.card:ℤ)*((S.card:ℤ)+(order P L:ℤ)) := by exact_mod_cast b
  have f (l : L) : (sec S l:ℤ)^2 + 8 ≤ 6*(sec S l:ℤ) := by
    have h := lo l; have H := hi l; have h' := hn l
    interval_cases e : sec S l <;> omega
  have sum := Finset.sum_le_sum (s:=(univ : Finset L)) (fun l _ => f l)
  simp only [sum_add_distrib,← Finset.mul_sum,sum_const,card_univ,nsmul_eq_mul,a',b',card_lines P L] at sum
  push_cast at sum
  have q : (5:ℤ) ≤ order P L := by exact_mod_cast hq
  nlinarith [sq_nonneg (2*(S.card:ℤ) -5*(order P L:ℤ)-6),
    mul_nonneg (show 0 ≤ (order P L:ℤ)-5 by omega) (show 0 ≤ (order P L:ℤ)+1 by omega)]
end
end BlockingFour

namespace BlockingFour
open Configuration ProjectivePlane Finset
open scoped Classical
noncomputable section
variable {P L : Type*} [Membership P L] [Fintype P] [Fintype L] [ProjectivePlane P L]

def exterior (S : Finset P) (l : L) := (pts l : Finset P).filter (fun p => p ∉ S)
def through (D : Finset L) (p : P) := D.filter (fun l => p ∈ l)
lemma ext_card (S : Finset P) (l : L) : (exterior S l).card + sec S l = order P L + 1 := by
  classical
  have e : ((pts l : Finset P).filter (· ∈ S)) = S.filter (· ∈ l) := by ext x; simp [pts,and_comm]
  have h := Finset.card_filter_add_card_filter_not (s:=(pts l : Finset P)) (fun p => p ∈ S)
  rw [e,cpts] at h
  exact Nat.add_comm _ _ ▸ h

/-- Off the fixed line, each additional line meets its exterior points at most once. -/
lemma sparse_pencil (D : Finset L) (S : Finset P) (l : L) (b : ℕ)
    (room : (D.erase l).card < (exterior S l).card * (b+1)) :
    ∃ p ∈ exterior S l, (through (D.erase l) p).card ≤ b := by
  classical
  by_contra! hn
  have lower := Finset.sum_le_sum (s:=exterior S l) (fun p hp => show b+1 ≤ (through (D.erase l) p).card from hn p hp)
  have one (m) (hm : m ∈ D.erase l) :
      ((exterior S l).filter (fun p => p ∈ m)).card ≤ 1 := by
    apply Finset.card_le_one_iff.mpr
    intro x y hx hy
    obtain ⟨hx,hmx⟩ := mem_filter.mp hx
    obtain ⟨hy,hmy⟩ := mem_filter.mp hy
    have xl : x ∈ l := (mem_filter.mp (mem_filter.mp hx).1).2
    have yl : y ∈ l := (mem_filter.mp (mem_filter.mp hy).1).2
    exact (Nondegenerate.eq_or_eq hmx hmy xl yl).resolve_right (Finset.ne_of_mem_erase hm)
  have double : (∑ p ∈ exterior S l, (through (D.erase l) p).card) =
      ∑ m ∈ D.erase l, ((exterior S l).filter (fun p => p ∈ m)).card := by
    simp only [through,Finset.card_filter]; exact Finset.sum_comm
  rw [sum_const,smul_eq_mul,double] at lower
  have upper := Finset.sum_le_sum one
  simp only [sum_const,smul_eq_mul,Nat.mul_one] at upper
  omega

lemma through_erase (D : Finset L) (l : L) (p : P) (pl : p ∈ l) :
    (through D p).card = (through (D.erase l) p).card + (if l ∈ D then 1 else 0) := by
  classical
  by_cases h : l ∈ D
  · conv_lhs => rw [← insert_erase h]
    rw [through,filter_insert,if_pos pl,card_insert_of_notMem (by simp),if_pos h]
    rfl
  · simp [h,Finset.erase_eq_of_notMem h]

lemma token (S : Finset P) (lo : ∀ l : L, 1 ≤ sec S l) (hi : ∀ l : L, sec S l ≤ 4)
    {p : P} (hp : p ∉ S) (j : ℕ) (hj : j=2 ∨ j=3)
    (same : ∀ l ∈ through (defects S : Finset L) p, sec S l=j) :
    S.card % 3 = (order P L + 1 + (j-1)*(through (defects S : Finset L) p).card) % 3 := by
  classical
  let D := (defects S : Finset L)
  let J := (pen p : Finset L)
  have localEq (l : L) (hl : l∈J) :
      sec S l = 1 + (j-1)*(if l∈D then 1 else 0) + 3*(if sec S l=4 then 1 else 0) := by
    by_cases h : l∈D
    · have e := same l (Finset.mem_filter.mpr ⟨h,(Finset.mem_filter.mp hl).2⟩)
      rcases hj with rfl|rfl <;> simp [h,e]
    · have e : ¬ (sec S l=2 ∨ sec S l=3) := by simpa [D,defects] using h
      have x:=lo l; have y:=hi l
      interval_cases z : sec S l <;> simp_all
  have sum := Finset.sum_congr (s₁:=J) rfl localEq
  have left : (∑ l ∈ J, sec S l) = S.card := by simpa [J,hp] using pencil_sum (L:=L) S p
  have matchD : J.filter (·∈D) = through D p := by ext x; simp [J,through,pen,and_comm]
  simp only [sum_add_distrib,←Finset.mul_sum,←card_filter,sum_const,smul_eq_mul,Nat.mul_one,
    left,matchD] at sum
  have jc : J.card = order P L + 1 := cpen p
  rw [jc] at sum
  change S.card % 3 = (order P L + 1 + (j-1)*(through D p).card) % 3
  omega

theorem defect_gap (S : Finset P) (hq : 5 ≤ order P L) (lo : ∀ l : L, 1 ≤ sec S l)
    (hi : ∀ l : L, sec S l ≤ 4) : (defects S : Finset L) = ∅ ∨
      order P L ≤ (defects S : Finset L).card := by
  classical
  let D := (defects S : Finset L)
  change D = ∅ ∨ order P L ≤ D.card
  by_contra! h
  obtain ⟨t,ht⟩ := tangent_exists S hq lo hi
  have nt : t ∉ D := by simp [D,defects,ht]
  have ext (l : L) {p} (hp : p ∈ exterior S l) : p ∈ l ∧ p ∉ S :=
    ⟨(mem_filter.mp (mem_filter.mp hp).1).2,(mem_filter.mp hp).2⟩
  have room0 : (D.erase t).card < (exterior S t).card * (0+1) := by
    have c := ext_card S t
    rw [ht] at c
    rw [erase_eq_of_notMem nt]; omega
  obtain ⟨p,hp,empty⟩ := sparse_pencil D S t 0 room0
  have pc : (through D p).card = 0 := by
    rw [through_erase D t p (ext t hp).1,if_neg nt]; omega
  have base := token S lo hi (ext t hp).2 2 (Or.inl rfl) (by
    intro l hl; exact False.elim (by rw [Finset.card_eq_zero.mp pc] at hl; simpa using hl))
  change S.card % 3 = (order P L + 1 + _*(through D p).card) % 3 at base
  rw [pc] at base
  simp at base
  have noTwo (l : L) : sec S l ≠ 2 := by
    intro hl
    have ld : l ∈ D := by simp [D,defects,hl]
    have room : (D.erase l).card < (exterior S l).card * (0+1) := by
      have c := ext_card S l
      rw [hl] at c
      rw [card_erase_of_mem ld]; omega
    obtain ⟨x,hx,small⟩ := sparse_pencil D S l 0 room
    have cx : (through D x).card = 1 := by rw [through_erase D l x (ext l hx).1,if_pos ld]; omega
    have notable : l ∈ through D x := mem_filter.mpr ⟨ld,(ext l hx).1⟩
    have unique (m) (hm : m ∈ through D x) : m=l :=
      Finset.card_le_one_iff.mp cx.le hm notable
    have b := token S lo hi (ext l hx).2 2 (Or.inl rfl) (fun m hm => unique m hm ▸ hl)
    change S.card % 3 = (order P L + 1 + _*(through D x).card) % 3 at b
    rw [cx] at b; omega
  obtain ⟨l,hl⟩ := h.1
  have threes (m : L) (hm : m∈D) : sec S m = 3 :=
    ((Finset.mem_filter.mp hm).2).resolve_left (noTwo m)
  have room : (D.erase l).card < (exterior S l).card * (1+1) := by
    have c := ext_card S l; rw [threes l hl] at c
    rw [card_erase_of_mem hl]; omega
  obtain ⟨x,hx,small⟩ := sparse_pencil D S l 1 room
  have cx := through_erase D l x (ext l hx).1
  rw [if_pos hl] at cx
  have b := token S lo hi (ext l hx).2 3 (Or.inr rfl) (fun m hm => threes m (mem_filter.mp hm).1)
  change S.card % 3 = (order P L + 1 + _*(through D x).card) % 3 at b
  omega

theorem sharpened_band (S : Finset P) (hq : 5 ≤ order P L) (lo : ∀ l : L, 1 ≤ sec S l)
    (hi : ∀ l : L, sec S l ≤ 4) (ne : (defects S : Finset L) ≠ ∅) :
    (2*(S.card:ℤ)-4*(order P L:ℤ)-5)^2 ≤ 16*(order P L:ℤ)+9 := by
  have gap : (order P L:ℤ) ≤ (defects S : Finset L).card := by
    exact_mod_cast ((defect_gap S hq lo hi).resolve_left ne)
  linarith [defect_identity S lo hi]
end
end BlockingFour

namespace BlockingFour
open Configuration ProjectivePlane Finset
open scoped Classical
variable {P L : Type*} [Membership P L] [Fintype P] [Fintype L] [ProjectivePlane P L]

theorem order13_band (S : Finset P) (hq : order P L = 13)
    (lo : ∀ l : L, 1 ≤ sec S l) (hi : ∀ l : L, sec S l ≤ 4) :
    22 ≤ S.card ∧ S.card ≤ 35 := by
  have id := defect_identity S lo hi
  have gap := defect_gap S (by omega) lo hi
  rw [hq] at id gap
  norm_num at id
  let u : ℤ := 2*(S.card:ℤ)-57
  have e : u^2 + 8*((defects S : Finset L).card:ℤ) = 321 := by dsimp [u]; linarith
  rcases gap with h | h
  · rw [h] at e
    simp at e
    by_cases a : 18 ≤ u
    · nlinarith [sq_nonneg (u-18)]
    by_cases b : u ≤ -18
    · nlinarith [sq_nonneg (u+18)]
    have bnd : 0 ≤ (17-u)*(17+u) := mul_nonneg (by omega) (by omega)
    nlinarith
  · have hz : (13:ℤ) ≤ (defects S : Finset L).card := by exact_mod_cast h
    have le : u^2 ≤ 217 := by linarith
    have a : u < 15 := by by_contra! hn; nlinarith [sq_nonneg (u-15)]
    have b : -15 < u := by by_contra! hn; nlinarith [sq_nonneg (u+15)]
    dsimp [u] at a b
    omega
end BlockingFour

namespace BlockingFour
open Configuration ProjectivePlane Finset
open scoped Classical
noncomputable section
variable {P L : Type*} [Membership P L] [Fintype P] [Fintype L] [ProjectivePlane P L]

def linesOf (S : Finset P) (j : ℕ) : Finset L := univ.filter (fun l => sec S l=j)
def deg (J : Finset L) (p : P) := (through J p).card

lemma mixed_pencil (S : Finset P) (p : P) (lo : ∀ l : L, 1 ≤ sec S l) (hi : ∀ l : L, sec S l≤4) :
    S.card + (if p∈S then order P L else 0) = order P L + 1 +
      deg (linesOf S 2 : Finset L) p + 2*deg (linesOf S 3 : Finset L) p + 3*deg (linesOf S 4 : Finset L) p := by
  classical
  have h (l : L) : sec S l = 1 + (if sec S l=2 then 1 else 0) +
       2*(if sec S l=3 then 1 else 0) + 3*(if sec S l=4 then 1 else 0) := by
    have a:=lo l; have b:=hi l; interval_cases e : sec S l <;> decide
  have sum := Finset.sum_congr (s₁:=pen p) rfl (fun l _ => h l)
  have e (j : ℕ) : (pen p).filter (fun l : L => sec S l=j) = through (linesOf S j) p := by
    ext x; simp [pen,through,linesOf,and_comm]
  simpa only [pencil_sum,sum_add_distrib,←Finset.mul_sum,←card_filter,sum_const,smul_eq_mul,
    Nat.mul_one,e,cpen,deg] using sum

lemma sum_deg_on (U : Finset P) (J : Finset L) :
    ∑ p ∈ U, deg J p = ∑ l ∈ J, sec U l := by
  simpa only [←Finset.card_filter,Nat.mul_one,deg,through] using incidence_sum U J (fun _ => 1)

lemma sum_deg_inside (S : Finset P) (j : ℕ) :
    ∑ p ∈ S, deg (linesOf S j : Finset L) p = (linesOf S j : Finset L).card*j := by
  rw [sum_deg_on]
  exact (Finset.sum_congr rfl (fun l hl => (mem_filter.mp hl).2)).trans (by simp [linesOf])

lemma sum_deg_outside (S : Finset P) (j : ℕ) :
    ∑ p ∈ (univ \ S), deg (linesOf S j : Finset L) p = (linesOf S j : Finset L).card*(order P L+1-j) := by
  rw [sum_deg_on]
  have h (l : L) (hl : l ∈ linesOf S j) : sec (univ \ S) l = order P L+1-j := by
    have e : sec (univ \ S) l = (exterior S l).card := by
      unfold sec; apply congrArg Finset.card; ext x; simp [exterior,pts,and_comm]
    have b:=ext_card S l; rw [(mem_filter.mp hl).2] at b
    omega
  exact (Finset.sum_congr rfl h).trans (by simp)

lemma sum_deg_pairs (J : Finset L) :
    ∑ p : P, deg J p*(deg J p-1) = J.card*(J.card-1) := by
  classical
  have dual := moments (P:=Dual L) (L:=Dual P) J
  rw [Configuration.ProjectivePlane.Dual.order] at dual
  change (∑ p : P, deg J p) = J.card*(order P L+1) ∧ (∑ p : P, (deg J p)^2) = J.card*(J.card+order P L) at dual
  have id (x : ℕ) : x*(x-1)+x=x^2 := by cases x <;> simp <;> ring
  have sm := Finset.sum_congr (s₁:=(univ : Finset P)) rfl (fun p _ => id (deg J p))
  rw [sum_add_distrib,dual.1,dual.2] at sm
  have cc := id J.card
  simp only [Nat.mul_add,Nat.mul_one] at sm
  rw [←pow_two,←cc] at sm
  omega

lemma defect_split (S : Finset P) :
    (defects S : Finset L).card = (linesOf S 2 : Finset L).card+(linesOf S 3 : Finset L).card := by
  classical
  have e : (defects S : Finset L) = linesOf S 2 ∪ linesOf S 3 := by ext x; simp [defects,linesOf]
  rw [e,card_union_of_disjoint]
  apply Finset.disjoint_left.mpr
  intro x a b
  have a':= (mem_filter.mp a).2
  have b':= (mem_filter.mp b).2
  omega

theorem excludes35 (S : Finset P) (hq : order P L = 13)
    (lo : ∀ l : L, 1 ≤ sec S l) (hi : ∀ l : L, sec S l ≤ 4) : S.card ≠ 35 := by
  classical
  intro hk
  let B : Finset L := linesOf S 2
  let C : Finset L := linesOf S 3
  have tot := defect_identity S lo hi
  rw [defect_split,hq,hk] at tot
  change (2*(35:ℤ)-4*13-5)^2 + 8*((B.card+C.card:ℕ):ℤ) = 24*13+9 at tot
  have nb : B.card+C.card=19 := by omega
  have pin (p) (hp : p∈S) : 2 ≤ 2*deg B p + deg C p := by
    have e:=mixed_pencil S p lo hi
    rw [if_pos hp,hq,hk] at e
    change _ = _ + deg B p + 2*deg C p + _ at e
    omega
  have ins := Finset.sum_le_sum (s:=S) pin
  have iB := sum_deg_inside (L:=L) S 2
  have iC := sum_deg_inside (L:=L) S 3
  change (∑ p ∈ S, deg B p) = B.card*2 at iB
  change (∑ p ∈ S, deg C p) = C.card*3 at iC
  simp only [sum_const,smul_eq_mul,sum_add_distrib,←Finset.mul_sum,iB,iC,hk] at ins
  have low : 13 ≤ B.card := by omega
  let U := (univ \ S)
  have pout (p) (hp : p∈U) : 2*deg B p ≤ 2*deg C p + deg B p*(deg B p-1) := by
    have e:=mixed_pencil S p lo hi
    rw [if_neg (mem_sdiff.mp hp).2,hq,hk] at e
    change _ = _ + deg B p + 2*deg C p + _ at e
    by_cases ha : 3 ≤ deg B p
    · have hh : 2 ≤ deg B p-1 := by omega
      nlinarith [Nat.mul_le_mul_left (deg B p) hh]
    · have small : deg B p=0 ∨ deg B p=1 ∨ deg B p=2 := by omega
      rcases small with h|h|h <;> rw [h] at e ⊢ <;> norm_num at e ⊢ <;> omega
  have extSum := Finset.sum_le_sum (s:=U) pout
  have oB := sum_deg_outside (L:=L) S 2
  have oC := sum_deg_outside (L:=L) S 3
  rw [hq] at oB oC
  change (∑ p ∈ U, deg B p) = B.card*12 at oB
  change (∑ p ∈ U, deg C p) = C.card*11 at oC
  simp only [sum_add_distrib,←Finset.mul_sum,oB,oC] at extSum
  have pairs := Finset.sum_le_sum_of_subset (f:=fun p => deg B p*(deg B p-1)) (Finset.subset_univ U)
  rw [sum_deg_pairs] at pairs
  have hbf : B.card - 1 + 1 = B.card := by omega
  have hbound : B.card ≤ 19 := by omega
  have nonneg := Nat.mul_le_mul_left (B.card-13) hbound
  interval_cases e : B.card <;> omega

theorem order13_refined (S : Finset P) (hq : order P L = 13)
    (lo : ∀ l : L, 1 ≤ sec S l) (hi : ∀ l : L, sec S l ≤ 4) : 22 ≤ S.card ∧ S.card ≤ 34 := by
  have := order13_band S hq lo hi
  have := excludes35 S hq lo hi
  omega
end
end BlockingFour

namespace BlockingFour
open Configuration ProjectivePlane Finset
open scoped Classical
noncomputable section
variable {P L : Type*} [Membership P L] [Fintype P] [Fintype L] [ProjectivePlane P L]

lemma secant_total (S : Finset P) (lo : ∀ l : L, 1 ≤ sec S l) (hi : ∀ l : L, sec S l≤4) :
    S.card*(order P L+1) = Fintype.card L + (linesOf S 2 : Finset L).card +
      2*(linesOf S 3 : Finset L).card + 3*(linesOf S 4 : Finset L).card := by
  classical
  have h (l : L) : sec S l = 1 + (if sec S l=2 then 1 else 0) +
       2*(if sec S l=3 then 1 else 0) + 3*(if sec S l=4 then 1 else 0) := by
    have a:=lo l; have b:=hi l; interval_cases e : sec S l <;> decide
  have sum := Finset.sum_congr (s₁:=(univ : Finset L)) rfl (fun l _ => h l)
  simpa only [(moments (L:=L) S).1,sum_add_distrib,←Finset.mul_sum,←card_filter,sum_const,
    smul_eq_mul,card_univ,Nat.mul_one,linesOf] using sum

lemma size22_spectrum (S : Finset P) (hq : order P L=13) (hk : S.card=22)
    (lo : ∀ l : L, 1 ≤ sec S l) (hi : ∀ l : L, sec S l ≤ 4) :
    (linesOf S 2 : Finset L).card=0 ∧ (linesOf S 3 : Finset L).card=19 ∧
    (linesOf S 4 : Finset L).card=29 := by
  classical
  let B : Finset L := linesOf S 2
  let C : Finset L := linesOf S 3
  let D : Finset L := linesOf S 4
  let U := (univ \ S)
  have tot := defect_identity S lo hi
  rw [defect_split,hq,hk] at tot
  change (2*(22:ℤ)-4*13-5)^2 + 8*((B.card+C.card:ℕ):ℤ) = 24*13+9 at tot
  have nb : B.card+C.card=19 := by omega
  have sm:= secant_total S lo hi
  rw [card_lines P L,hq,hk] at sm
  change 308=183+B.card+2*C.card+3*D.card at sm
  have uc : U.card=161 := by simp [U,card_sdiff_of_subset,card_points P L,hq,hk]
  have pt (p) (hp : p∈U) : 2 ≤ deg B p+2*deg C p ∧
      2 ≤ 2*deg C p+deg B p*(deg B p-1) ∧
      2+2*deg B p ≤ 2*deg C p+3*(deg B p*(deg B p-1)) := by
    have e:=mixed_pencil S p lo hi
    rw [if_neg (mem_sdiff.mp hp).2,hq,hk] at e
    change 22 = 14+deg B p+2*deg C p+3*deg D p at e
    have bo : deg B p ≤ 8 := by omega
    interval_cases h : deg B p <;> omega
  have h1 := Finset.sum_le_sum (s:=U) (fun p hp => (pt p hp).1)
  have h2 := Finset.sum_le_sum (s:=U) (fun p hp => (pt p hp).2.1)
  have h3 := Finset.sum_le_sum (s:=U) (fun p hp => (pt p hp).2.2)
  have oB := sum_deg_outside (L:=L) S 2
  have oC := sum_deg_outside (L:=L) S 3
  rw [hq] at oB oC
  change (∑ p ∈ U, deg B p) = B.card*12 at oB
  change (∑ p ∈ U, deg C p) = C.card*11 at oC
  simp only [sum_add_distrib,←Finset.mul_sum,oB,oC,sum_const,smul_eq_mul,uc] at h1 h2 h3
  have pairs := Finset.sum_le_sum_of_subset (f:=fun p => deg B p*(deg B p-1)) (Finset.subset_univ U)
  rw [sum_deg_pairs] at pairs
  have maxB : B.card≤9 := by omega
  change B.card=0 ∧ C.card=19 ∧ D.card=29
  interval_cases e : B.card <;> omega
end
end BlockingFour

namespace BlockingFour
open Configuration ProjectivePlane Finset
open scoped Classical
noncomputable section
variable {P L : Type*} [Membership P L] [Fintype P] [Fintype L] [ProjectivePlane P L]

lemma line_incidence (J : Finset L) (l : L) :
    ∑ p ∈ (pts l : Finset P), deg J p = J.card + (if l∈J then order P L else 0) := by
  have h := pencil_sum (P:=Dual L) (L:=Dual P) J l
  rw [Configuration.ProjectivePlane.Dual.order] at h
  exact h

lemma sec_pairs (S : Finset P) : (∑ l : L, sec S l*(sec S l-1)) = S.card*(S.card-1) := by
  exact sum_deg_pairs (P:=Dual L) (L:=Dual P) S

lemma deg_positive {J : Finset L} {l : L} {p : P} (jl : l ∈ J) (pl : p ∈ l) :
    0 < deg J p := Finset.card_pos.mpr ⟨l,Finset.mem_filter.mpr ⟨jl,pl⟩⟩

theorem excludes22 (S : Finset P) (hq : order P L=13)
    (lo : ∀ l : L, 1 ≤ sec S l) (hi : ∀ l : L, sec S l ≤ 4) : S.card ≠ 22 := by
  classical
  intro hk
  let B : Finset L := linesOf S 2
  let C : Finset L := linesOf S 3
  let D : Finset L := linesOf S 4
  let U := (univ \ S)
  let A := S.filter (fun p => deg C p=0)
  obtain ⟨bc,cc,dc⟩ := size22_spectrum S hq hk lo hi
  change B.card=0 at bc
  change C.card=19 at cc
  change D.card=29 at dc
  have be : B=∅ := card_eq_zero.mp bc
  have noB (p : P) : deg B p=0 := by simp [be,deg,through]
  have adef (p : P) : p∈A ↔ p∈S ∧ deg C p=0 := mem_filter
  have eqp (p : P) : 22+(if p∈S then 13 else 0) = 14+2*deg C p+3*deg D p := by
    have e:=mixed_pencil S p lo hi
    rw [hq,hk] at e
    change _=14+deg B p+2*deg C p+3*deg D p at e
    simpa [noB] using e
  have inside (p) (hp : p∈S) : deg C p=0 ∨ deg C p=3 ∨ deg C p=6 ∨ deg C p=9 := by
    have e:=eqp p; rw [if_pos hp] at e; omega
  have outside (p) (hp : p∉S) : deg C p=1 ∨ deg C p=4 := by
    have e:=eqp p; rw [if_neg hp] at e; omega
  have oi := sum_deg_outside (L:=L) S 3
  rw [hq,cc] at oi
  change (∑ p ∈ U, deg C p)=209 at oi
  have ii := sum_deg_inside (L:=L) S 3
  rw [cc] at ii
  change (∑ p ∈ S, deg C p)=57 at ii
  have uc : U.card=161 := by simp [U,card_sdiff_of_subset,card_points P L,hq,hk]
  let pair (p : P) := deg C p*(deg C p-1)
  have outp (p) (hp : p∈U) : pair p+4=4*deg C p := by
    rcases outside p (mem_sdiff.mp hp).2 with h|h <;> simp [pair,h]
  have oo:= Finset.sum_congr rfl outp
  simp only [sum_add_distrib,←Finset.mul_sum,oi,sum_const,smul_eq_mul,uc] at oo
  have zz := sum_deg_pairs (P:=P) C
  change (∑ p : P, pair p)=C.card*(C.card-1) at zz
  rw [cc] at zz
  have spl := Finset.sum_sdiff (s₁:=S) (s₂:=univ) (Finset.subset_univ S) (f:=pair)
  change (∑ p ∈ U, pair p) + (∑ p ∈ S, pair p) = _ at spl
  have ip : (∑ p ∈ S, pair p)=150 := by omega
  have w1 (p) (hp : p∈S) : pair p = 2*deg C p+18*(if deg C p=6 then 1 else 0)+54*(if deg C p=9 then 1 else 0) := by
    rcases inside p hp with h|h|h|h <;> simp [pair,h]
  have w2 (p) (hp : p∈S) : deg C p+3*(if deg C p=0 then 1 else 0) =
      3+3*(if deg C p=6 then 1 else 0)+6*(if deg C p=9 then 1 else 0) := by
    rcases inside p hp with h|h|h|h <;> simp [h]
  have a1:=Finset.sum_congr rfl w1
  have a2:=Finset.sum_congr rfl w2
  simp only [sum_add_distrib,←Finset.mul_sum,ip,ii,←card_filter,sum_const,smul_eq_mul,hk] at a1 a2
  have ac : A.card=5 := by change (S.filter _).card=5; omega
  have n9 : (S.filter (fun p => deg C p=9))=∅ := card_eq_zero.mp (by omega)
  have inrange (p) (hp : p∈S) : deg C p=0 ∨ deg C p=3 ∨ deg C p=6 := by
    have h := inside p hp
    have nn : p ∉ S.filter (fun p => deg C p=9) := by simp [n9]
    simp [hp] at nn
    omega
  have Adeg (p) (hp : p∈A) : deg D p=7 := by
    obtain ⟨ps,z⟩ := (adef p).mp hp
    have e:=eqp p; rw [if_pos ps,z] at e; omega
  have cut (l) (hl : l∈D) : 1 ≤ sec A l ∧ sec A l ≤ 2 := by
    have ls : sec S l=4 := (mem_filter.mp hl).2
    have nc : l∉C := fun h => by have nd : sec S l=3 := (mem_filter.mp h).2; omega
    have lc := line_incidence (P:=P) C l
    rw [cc,if_neg nc] at lc
    have inequalities (p) (hp : p∈pts l) :
        1+2*(if p∈S then 1 else 0) ≤ deg C p+3*(if p∈A then 1 else 0) ∧
        deg C p+6*(if p∈A then 1 else 0) ≤ 1+5*(if p∈S then 1 else 0) := by
      have dl := deg_positive hl (mem_filter.mp hp).2
      by_cases ps : p∈S
      · rcases inrange p ps with h|h|h <;> simp [adef,ps,h]
      · have e:=eqp p; rw [if_neg ps] at e
        simp [adef,ps]; omega
    have a := Finset.sum_le_sum (s:=pts l) (fun p hp => (inequalities p hp).1)
    have b := Finset.sum_le_sum (s:=pts l) (fun p hp => (inequalities p hp).2)
    have ic (T : Finset P) : ((pts l).filter (· ∈ T)).card=sec T l := by
      unfold sec; apply congrArg Finset.card; ext p; simp [pts,and_comm]
    simp only [sum_add_distrib,←Finset.mul_sum,lc,←card_filter,sum_const,smul_eq_mul,ic,cpts,hq,ls] at a b
    omega
  have left (l : L) : sec A l*(sec A l-1)+2*(if l∈D then 1 else 0) =
      2*(if l∈D then sec A l else 0) := by
    by_cases ld : l∈D
    · obtain ⟨cl,ch⟩:=cut l ld
      interval_cases h : sec A l <;> simp [ld]
    · have s0 : sec A l ≤ sec S l := Finset.card_le_card (Finset.filter_subset_filter _ (Finset.filter_subset _ _))
      have aa:=lo l; have bb:=hi l
      have notwo : sec S l≠2 := by
        intro h; have mem : l∈B := mem_filter.mpr ⟨mem_univ _,h⟩; simp [be] at mem
      have nofour : sec S l≠4 := fun h => ld (mem_filter.mpr ⟨mem_univ _,h⟩)
      have bound : sec A l ≤ 1 := by
        by_cases k : sec S l=3
        · have lC : l∈C := mem_filter.mpr ⟨mem_univ _,k⟩
          have none : A.filter (fun p => p∈l)=∅ := by
            apply Finset.eq_empty_iff_forall_notMem.mpr
            intro p hp
            obtain ⟨pa,pl⟩:=mem_filter.mp hp
            have zero := ((adef p).mp pa).2
            have pos := deg_positive lC pl
            omega
          simp [sec,none]
        · omega
      have sub : sec A l-1=0 := by omega
      simp [ld,sub]
  have lsum:=Finset.sum_congr (s₁:=(univ : Finset L)) rfl (fun l _ => left l)
  have flags := sum_deg_on A D
  have da:=Finset.sum_congr rfl Adeg
  simp only [sum_const,smul_eq_mul,ac] at da
  have ds : (∑ l : L, (if l∈D then sec A l else 0))=35 := by simpa [←flags,da]
  have dcard : (∑ l : L, (if l∈D then 1 else 0))=29 := by simpa [←card_filter] using dc
  simp only [sum_add_distrib,←Finset.mul_sum,sec_pairs,ac,ds,dcard] at lsum
  omega

theorem order13_final (S : Finset P) (hq : order P L=13)
    (lo : ∀ l : L, 1 ≤ sec S l) (hi : ∀ l : L, sec S l ≤ 4) : 23 ≤ S.card ∧ S.card ≤ 34 := by
  have := order13_refined S hq lo hi
  have := excludes22 S hq lo hi
  omega
end
end BlockingFour

#print axioms BlockingFour.order13_final
#print axioms BlockingFour.sharpened_band
