import BlockingFourOrder13
/-! Reconstruction from secant residues and a single saturating moment for any inclusive cap. -/
namespace BlockingFour
open Configuration ProjectivePlane Finset
open scoped Classical
noncomputable section
variable {P L : Type*} [Membership P L] [Fintype P] [Fintype L] [ProjectivePlane P L]

def pencilWeight (w : L → ℤ) (p : P) : ℤ := ∑ l ∈ (pen p : Finset L), w l

def residueMoment (S : Finset P) (m : ℕ) (w : L → ℤ) : Prop :=
  let q : ℤ := order P L
  let k : ℤ := S.card
  let v : ℤ := Fintype.card L
  (∀ l, 0≤w l ∧ w l< m) ∧
  ((m:ℤ) ∣ (∑ l, w l)-(k*(q+1)-v)) ∧
  (∑ l, w l*((m:ℤ)-w l)) = (m+2:ℤ)*k*(q+1)-k*(k+q)-(m+1:ℤ)*v ∧
  ∀ p : P, (m:ℤ) ∣ pencilWeight w p-(k-q-1+q*(if p∈S then 1 else 0))

lemma pencil_weight_sum (w : L → ℤ) (l : L) :
    ∑ p ∈ (pts l : Finset P), pencilWeight w p = (∑ t, w t)+(order P L:ℤ)*w l := by
  classical
  have n (t : L) : ((pts l : Finset P).filter (fun p => p∈t)).card = 1+(if t=l then order P L else 0) := by
    by_cases h : t=l
    · subst t
      have e : (pts l : Finset P).filter (fun p => p∈l) = pts l := by ext p; simp [pts]
      simp [e,cpts,Nat.add_comm]
    · simp only [h,if_false,Nat.add_zero]
      exact common_card (P:=Dual L) (L:=Dual P) (Ne.symm h)
  have localEq (t : L) : (∑ p ∈ (pts l : Finset P), if p∈t then w t else 0) =
      w t+(if t=l then (order P L:ℤ)*w l else 0) := by
    rw [←Finset.sum_filter]
    simp only [sum_const,nsmul_eq_mul,n]
    by_cases h : t=l <;> simp [h] <;> ring
  unfold pencilWeight pen
  simp_rw [Finset.sum_filter]
  rw [Finset.sum_comm]
  simp_rw [localEq]
  simp [sum_add_distrib]

lemma cap_moment (S : Finset P) (m : ℤ) :
    (∑ l : L, ((sec S l:ℤ)-1)*(m-((sec S l:ℤ)-1))) =
    (m+2)*(S.card:ℤ)*((order P L:ℤ)+1)-(S.card:ℤ)*((S.card:ℤ)+(order P L:ℤ))-
      (m+1)*(Fintype.card L:ℤ) := by
  obtain ⟨a,b⟩:=moments (L:=L) S
  have aa : (∑ l : L, (sec S l:ℤ))=(S.card:ℤ)*((order P L:ℤ)+1) := by exact_mod_cast a
  have bb : (∑ l : L, (sec S l:ℤ)^2)=(S.card:ℤ)*((S.card:ℤ)+(order P L:ℤ)) := by exact_mod_cast b
  have e (l : L) : ((sec S l:ℤ)-1)*(m-((sec S l:ℤ)-1)) =
      (m+2)*(sec S l:ℤ)-(sec S l:ℤ)^2-(m+1) := by ring
  simp_rw [e]
  simp only [sum_sub_distrib,←Finset.mul_sum,aa,bb,sum_const,card_univ,nsmul_eq_mul]
  ring

private lemma scalar_cap {m r t : ℤ} (hm : 0< m) (hr : 0≤r ∧ r< m) (dv : m ∣ t-r) :
    t*(m-t) ≤ r*(m-r) ∧ (t*(m-t)=r*(m-r) → t=r ∨ (t=m ∧ r=0)) := by
  have nr : 0≤r*(m-r) := mul_nonneg hr.1 (by omega)
  by_cases neg : t<0
  · have lt : t*(m-t)<0 := mul_neg_of_neg_of_pos neg (by omega)
    exact ⟨by omega,by omega⟩
  by_cases big : m<t
  · have lt : t*(m-t)<0 := mul_neg_of_pos_of_neg (by omega) (by omega)
    exact ⟨by omega,by omega⟩
  obtain ⟨z,hz⟩:=dv
  have nn : 0≤z := by
    by_contra! h
    have :=mul_le_mul_of_nonneg_left (show z≤ -1 by omega) hm.le
    nlinarith
  have sm : z≤1 := by
    by_contra! h
    have :=mul_le_mul_of_nonneg_left (show 2≤z by omega) hm.le
    nlinarith
  interval_cases z
  · have h:t=r := by simp at hz; omega
    simp [h]
  · have h:t=m ∧ r=0 := by simp only [mul_one] at hz; omega
    simp [h.1,h.2]

private lemma cancel_mod {m q : ℕ} {u : ℤ} (cop : m.Coprime q) (d : (m:ℤ) ∣ (q:ℤ)*u) :
    (m:ℤ) ∣ u := by
  apply Int.dvd_of_dvd_mul_right_of_gcd_one d
  exact cop

/-- Label data force the stated line sizes, with two possible sizes only for label zero. -/
theorem sizes_of_residueMoment (S : Finset P) (m : ℕ) (hm : 0< m) (cop : m.Coprime (order P L))
    (w : L→ℤ) (fit : residueMoment S m w) (l : L) :
    (sec S l:ℤ)=1+w l ∨ ((sec S l:ℤ)=(m:ℤ)+1 ∧ w l=0) := by
  classical
  obtain ⟨bounds,total,moment,pt⟩:=fit
  let q : ℤ := order P L
  let k : ℤ := S.card
  have recover (t : L) : (m:ℤ) ∣ (sec S t:ℤ)-1-w t := by
    have d:=Finset.dvd_sum (s:=pts t) (fun p _ => pt p)
    have ic : (∑ p ∈ (pts t : Finset P), (if p∈S then (1:ℤ) else 0))=(sec S t:ℤ) := by
      rw [←sum_filter]
      have h : (pts t).filter (·∈S)=S.filter (·∈t) := by ext p; simp [pts,and_comm]
      simp [h,sec]
    simp only [sum_sub_distrib,sum_add_distrib,←Finset.mul_sum,ic,pencil_weight_sum,sum_const,
      nsmul_eq_mul,cpts] at d
    have dv:=dvd_sub total d
    rw [card_lines P L] at dv
    push_cast at dv
    apply cancel_mod cop
    convert dv using 1 <;> first | rfl | ring
  let f (t : L) := w t*((m:ℤ)-w t)-((sec S t:ℤ)-1)*((m:ℤ)-((sec S t:ℤ)-1))
  have non (t : L) : 0≤f t := by
    exact sub_nonneg.mpr (scalar_cap (by exact_mod_cast hm) (bounds t) (recover t)).1
  have eq : (∑ t : L, f t)=0 := by
    simp only [f,sum_sub_distrib,cap_moment]
    exact sub_eq_zero.mpr moment
  have atL := (Finset.sum_eq_zero_iff_of_nonneg (s:=univ) (fun t _=>non t)).mp eq l (mem_univ l)
  have endp:= (scalar_cap (by exact_mod_cast hm) (bounds l) (recover l)).2 (sub_eq_zero.mp atL).symm
  omega

/-- Every blocker supplies labels, including at m=1. -/
theorem residueMoment_of_sizes (S : Finset P) (m : ℕ) (hm : 0< m)
    (block : ∀ l : L, 1 ≤ sec S l ∧ sec S l≤ m+1) :
    ∃ w : L→ℤ, residueMoment S m w := by
  classical
  let w (l : L) : ℤ := if sec S l=m+1 then 0 else (sec S l:ℤ)-1
  refine ⟨w,?_,?_,?_,?_⟩
  · intro l
    have :=block l
    dsimp [w]; split_ifs <;> omega
  · have step (l : L) : (m:ℤ) ∣ w l-((sec S l:ℤ)-1) := by
      dsimp [w]; split_ifs with h
      · rw [h]; push_cast; simpa
      · simp
    have d:=Finset.dvd_sum (s:=(univ : Finset L)) (fun l _=>step l)
    have s : (∑ l : L,(sec S l:ℤ))=(S.card:ℤ)*((order P L:ℤ)+1) := by exact_mod_cast (moments (L:=L) S).1
    simpa only [sum_sub_distrib,s,sum_const,card_univ,nsmul_eq_mul,mul_one] using d
  · have step (l : L) : w l*((m:ℤ)-w l)=((sec S l:ℤ)-1)*((m:ℤ)-((sec S l:ℤ)-1)) := by
      dsimp [w]; split_ifs with h
      · rw [h]; push_cast; ring
      · rfl
    calc
      _ = _ := Finset.sum_congr rfl (fun l _ => step l)
      _ = _ := cap_moment S m
  · intro p
    have step (l : L) : (m:ℤ) ∣ w l-((sec S l:ℤ)-1) := by
      dsimp [w]; split_ifs with h
      · rw [h]; push_cast; simpa
      · simp
    have d:=Finset.dvd_sum (s:=pen p) (fun l _=>step l)
    have h : (∑ l ∈ (pen p : Finset L), (sec S l:ℤ))=(S.card:ℤ)+(if p∈S then (order P L:ℤ) else 0) := by
      have h:=pencil_sum (L:=L) S p
      split_ifs at * <;> exact_mod_cast h
    simp only [sum_sub_distrib,h,sum_const,nsmul_eq_mul,mul_one,cpen] at d
    unfold pencilWeight
    push_cast at d
    convert d using 1 <;> first | rfl | (split_ifs <;> ring)

theorem cap_residue_iff (S : Finset P) (m : ℕ) (hm : 0< m) (cop : m.Coprime (order P L)) :
    (∀ l : L, 1 ≤ sec S l ∧ sec S l≤ m+1) ↔ ∃ w : L→ℤ, residueMoment S m w := by
  constructor
  · exact residueMoment_of_sizes S m hm
  · rintro ⟨w,fit⟩ l
    have r:=sizes_of_residueMoment S m hm cop w fit l
    have h:=fit.1 l
    omega
/-- The candidate selected points read from line labels and a specified cardinality. -/
def recoveredSet (m k : ℕ) (w : L→ℤ) : Finset P :=
  univ.filter (fun p => (m:ℤ) ∣ pencilWeight w p-((k:ℤ)-1))

theorem recovered_eq (S : Finset P) (m : ℕ) (hm : 2≤ m) (cop : m.Coprime (order P L))
    (w : L→ℤ) (fit : residueMoment S m w) : recoveredSet m S.card w=S := by
  classical
  ext p
  simp only [recoveredSet,mem_filter,mem_univ,true_and]
  have h:=fit.2.2.2 p
  by_cases ps : p∈S
  · rw [if_pos ps] at h
    have dv : (m:ℤ) ∣ pencilWeight w p-((S.card:ℤ)-1) := by convert h using 1 <;> ring
    simp [ps,dv]
  · rw [if_neg ps] at h
    simp only [ps,iff_false]
    intro dv
    have diff:=dvd_sub h dv
    have d : (m:ℤ) ∣ (order P L:ℤ) := by convert diff using 1 <;> first | rfl | ring
    have one:=cop.eq_one_of_dvd (Int.natCast_dvd_natCast.mp d)
    omega

theorem fixed_size_residue_iff (m k : ℕ) (hm : 2≤ m) (cop : m.Coprime (order P L)) :
    (∃ S : Finset P, S.card=k ∧ ∀ l : L, 1 ≤ sec S l ∧ sec S l≤ m+1) ↔
    ∃ w : L→ℤ, (recoveredSet m k w : Finset P).card=k ∧
      residueMoment (recoveredSet m k w : Finset P) m w := by
  constructor
  · rintro ⟨S,cardS,hS⟩
    obtain ⟨w,fit⟩:=(cap_residue_iff S m (by omega) cop).mp hS
    have e:=recovered_eq S m hm cop w fit
    rw [cardS] at e
    exact ⟨w,e ▸ cardS,e ▸ fit⟩
  · rintro ⟨w,cardS,fit⟩
    exact ⟨_,cardS,(cap_residue_iff _ m (by omega) cop).mpr ⟨w,fit⟩⟩

/-- At modulus one the label congruences are vacuous and the saturating moment is impossible. -/
theorem no_cap_two (S : Finset P) : ¬ (∀ l : L, 1 ≤ sec S l ∧ sec S l≤2) := by
  intro h
  obtain ⟨w,fit⟩:=residueMoment_of_sizes S 1 (by decide) h
  have mom:=fit.2.2.1
  have wz (l : L) : w l=0 := by have := fit.1 l; omega
  simp only [wz,zero_mul,sum_const_zero,card_lines P L] at mom
  push_cast at mom
  have oq := one_lt_order P L
  have qr : (2:ℤ)≤order P L := by exact_mod_cast oq
  nlinarith [sq_nonneg (2*(S.card:ℤ)-2*(order P L:ℤ)-3),
    mul_nonneg (by omega : (0:ℤ)≤(order P L:ℤ)-2) (show (0:ℤ)≤order P L by positivity)]
end
end BlockingFour
