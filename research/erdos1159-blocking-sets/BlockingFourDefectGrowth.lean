import BlockingFourOrder13
/-! Quantitative lower bounds on the intermediate secants of a blocking four-arc. -/

namespace BlockingFour
open Configuration ProjectivePlane Finset
open scoped Classical
noncomputable section
variable {P L : Type*} [Membership P L] [Fintype P] [Fintype L] [ProjectivePlane P L]

lemma joint_deg (S : Finset P) (p : P) :
    deg (defects S : Finset L) p=deg (linesOf S 2 : Finset L) p+deg (linesOf S 3 : Finset L) p := by
  classical
  have e : through (defects S : Finset L) p = through (linesOf S 2) p ∪ through (linesOf S 3) p := by
    ext l; simp [through,linesOf,defects,or_and_right]
  unfold deg
  rw [e,card_union_of_disjoint]
  apply disjoint_left.mpr
  intro l a b
  have a':= (mem_filter.mp (mem_filter.mp a).1).2
  have b':= (mem_filter.mp (mem_filter.mp b).1).2
  omega

private lemma dpoly (x : ℕ) : x*(x-1)+x=x*x := by cases x <;> simp <;> ring

/-- The residue forced by a clean exterior point makes positive defect at least (4q−6)/3. -/
theorem residue_defect_bound (S : Finset P) (hq : 5 ≤ order P L)
    (lo : ∀ l : L, 1 ≤ sec S l) (hi : ∀ l : L, sec S l ≤ 4)
    (res : S.card % 3=(order P L+1)%3) (pos : 0<(defects S : Finset L).card) :
    4*order P L ≤ 3*(defects S : Finset L).card+6 := by
  classical
  let B : Finset L := linesOf S 2
  let C : Finset L := linesOf S 3
  let D : Finset L := defects S
  let U := (univ \ S)
  let f (J : Finset L) (p : P) := deg J p*(deg J p-1)
  have s (p) : deg D p=deg B p+deg C p := joint_deg S p
  have count : D.card=B.card+C.card := defect_split S
  have pp (p) (hp : p∈U) : 2*deg D p+f B p+f C p ≤ 2*f D p := by
    have e:=mixed_pencil S p lo hi
    rw [if_neg (mem_sdiff.mp hp).2,Nat.add_zero] at e
    change S.card=order P L+1+deg B p+2*deg C p+_ at e
    have mod : (deg B p+2*deg C p)%3=0 := by omega
    have h:=s p
    unfold f
    by_cases big : 3 ≤ deg D p
    · have ab : deg B p*(deg B p-1)+deg C p*(deg C p-1) ≤ deg D p*(deg D p-1) := by
        nlinarith [dpoly (deg B p),dpoly (deg C p),dpoly (deg D p),congrArg (fun x : ℕ => x*x) h]
      have hh : 2 ≤ deg D p-1 := by omega
      nlinarith [Nat.mul_le_mul_left (deg D p) hh]
    · have bnd : deg B p≤2 := by omega
      have cnd : deg C p≤2 := by omega
      interval_cases hb : deg B p <;> interval_cases hc : deg C p <;> simp_all
  have globally (p : P) : f B p+f C p ≤ 2*f D p := by
    have h:=s p
    unfold f
    nlinarith [dpoly (deg B p),dpoly (deg C p),dpoly (deg D p),congrArg (fun x : ℕ => x*x) h]
  have comp (p : P) : 2*(if p ∈ U then deg D p else 0)+f B p+f C p ≤ 2*f D p := by
    by_cases hp : p∈U
    · simpa [hp] using pp p hp
    · simpa [hp] using globally p
  have sums := Finset.sum_le_sum (s:=univ) (fun p _ => comp p)
  have ou : (∑ p : P, (if p ∈ U then deg D p else 0))=B.card*(order P L+1-2)+C.card*(order P L+1-3) := by
    rw [←Finset.sum_filter]
    simp only [Finset.filter_mem_eq_inter,Finset.univ_inter,s,Finset.sum_add_distrib]
    exact congrArg₂ (·+·) (sum_deg_outside (L:=L) S 2) (sum_deg_outside (L:=L) S 3)
  have ftotal (J : Finset L) : (∑ p : P, f J p)=J.card*(J.card-1) := sum_deg_pairs J
  simp only [sum_add_distrib,←Finset.mul_sum,ou,ftotal] at sums
  have sub₂ : order P L+1-2+1=order P L := by omega
  have sub₃ : order P L+1-3+2=order P L := by omega
  have bb := congrArg (fun x : ℕ => B.card*x) sub₂
  have cc := congrArg (fun x : ℕ => C.card*x) sub₃
  have cancel : (4*order P L)*D.card ≤ (3*D.card+6)*D.card := by
    change _=B.card*order P L at bb
    change _=C.card*order P L at cc
    have square : 2*(B.card*C.card) ≤ B.card*B.card+C.card*C.card := by
      zify; nlinarith [sq_nonneg ((B.card:ℤ)-C.card)]
    rw [count] at sums ⊢
    nlinarith [dpoly B.card,dpoly C.card,dpoly (B.card+C.card),
      square]
  exact Nat.le_of_mul_le_mul_right cancel pos
/-- An exterior-covering family of q lines with at most four uncovered points per line
has bounded concurrency and a quadratic restriction on its size. -/
lemma covering_pencils (S : Finset P) (D : Finset L) (size : D.card=order P L)
    (hi : ∀ l : L, sec S l≤4) (cover : ∀ p∉S, 1≤deg D p) :
    order P L*(order P L-1)+4*(Fintype.card P-S.card) ≤ 4*(order P L*(order P L+1)) := by
  classical
  have modest (p : P) : deg D p ≤ 4 := by
    obtain ⟨l,hl,ld⟩ : ∃ l ∈ (pen p : Finset L), l∉D := by
      by_contra! no
      have sub : (pen p : Finset L) ⊆ D := fun l hl => no l hl
      have := card_le_card sub
      rw [cpen,size] at this; omega
    have pl : p∈l := (mem_filter.mp hl).2
    have mem : p∈(pts l : Finset P) := mem_filter.mpr ⟨mem_univ _,pl⟩
    have point (x : P) : (if x∉S then 1 else 0)+(if x=p then deg D p-1 else 0) ≤ deg D x := by
      by_cases xp : x=p
      · subst x; by_cases ps : p∈S
        · simp [ps]
        · have h:=cover p ps; simp [ps]; omega
      · by_cases xs : x∈S <;> simp [xs,xp] <;> exact cover _ xs
    have tot:=Finset.sum_le_sum (s:=pts l) (fun x _ => point x)
    have line := line_incidence (P:=P) D l
    rw [if_neg ld,size,Nat.add_zero] at line
    simp only [sum_add_distrib,←card_filter,Finset.sum_ite_eq',if_pos mem,line] at tot
    change (exterior S l).card + _ ≤ _ at tot
    have := ext_card S l; have := hi l
    omega
  have one (p : P) : deg D p*(deg D p-1)+4*(if p∉S then 1 else 0) ≤ 4*deg D p := by
    have h:=modest p
    by_cases ps : p∈S
    · interval_cases e : deg D p <;> simp [ps]
    · have h' := cover p ps
      interval_cases e : deg D p <;> simp [ps]
  have all:=Finset.sum_le_sum (s:=univ) (fun p _=>one p)
  have sumD : (∑ p : P, deg D p)=D.card*(order P L+1) := by
    have dual := (moments (P:=Dual L) (L:=Dual P) D).1
    rw [Configuration.ProjectivePlane.Dual.order] at dual
    exact dual
  have co : ((univ : Finset P).filter (fun p => p∉S)).card=Fintype.card P-S.card := by
    have e : ((univ : Finset P).filter (fun p => p∉S)) = univ \ S := by ext x; simp
    simp [e,card_sdiff_of_subset]
  simpa only [sum_add_distrib,←Finset.mul_sum,←card_filter,sum_deg_pairs,sumD,co,size] using all

theorem strict_gap (S : Finset P) (hq : 11≤order P L) (lo : ∀ l : L, 1 ≤ sec S l)
    (hi : ∀ l : L, sec S l≤4) (ne : (defects S : Finset L)≠∅) :
    order P L+1≤(defects S : Finset L).card := by
  classical
  have pos := card_pos.mpr (nonempty_iff_ne_empty.mpr ne)
  have gap := (defect_gap S (by omega) lo hi).resolve_left ne
  by_contra! hn
  have eq : (defects S : Finset L).card=order P L := by omega
  by_cases r : S.card % 3=(order P L+1)%3
  · have := residue_defect_bound S (by omega) lo hi r pos; omega
  have cover (p : P) (ps : p∉S) : 1≤deg (defects S : Finset L) p := by
    have j:=joint_deg (L:=L) S p
    have e:=mixed_pencil S p lo hi
    rw [if_neg ps,Nat.add_zero] at e
    omega
  have cnt:=covering_pencils S (defects S : Finset L) eq hi cover
  have bigS := S.card_le_univ
  rw [card_points P L] at bigS cnt
  have pp : ∃ p∈S, True := by
    obtain ⟨l,_⟩ := tangent_exists S (by omega) lo hi
    obtain ⟨p,hp⟩ := Finset.card_pos.mp (lo l)
    exact ⟨p,(mem_filter.mp hp).1,trivial⟩
  obtain ⟨p,hp,_⟩:=pp
  have upper := Finset.sum_le_sum (s:=pen p) (fun l _ => hi l)
  rw [pencil_sum,if_pos hp,sum_const,cpen,smul_eq_mul] at upper
  have hsub : order P L-1+1=order P L := by omega
  have qa := congrArg (fun z : ℕ => order P L*z) hsub
  have qs : order P L≤13 := by
    by_contra! no
    have v := Nat.sub_add_cancel bigS
    nlinarith [Nat.mul_le_mul_right (order P L-14) no,qa]
  have ident:=defect_identity S lo hi
  rw [eq] at ident
  have kmax : S.card≤43 := by omega
  interval_cases e : order P L <;> interval_cases k : S.card <;> norm_num at ident
end
end BlockingFour

namespace BlockingFour
open Configuration ProjectivePlane Finset
open scoped Classical
noncomputable section
variable {P L : Type*} [Membership P L] [Fintype P] [Fintype L] [ProjectivePlane P L]

lemma pencil_not_full (S : Finset P) (j : ℕ) (hq : 11≤order P L) (small : j+3≤order P L)
    (lo : ∀ l : L, 1 ≤ sec S l) (hi : ∀ l : L, sec S l≤4)
    (size : (defects S : Finset L).card=order P L+j) (p : P) :
    ¬ (pen p : Finset L) ⊆ defects S := by
  classical
  intro full
  let D : Finset L := defects S
  change (pen p : Finset L) ⊆ D at full
  change D.card=order P L+j at size
  have eq : through D p=pen p := by
    ext l
    constructor
    · intro h; exact mem_filter.mpr ⟨mem_univ _,(mem_filter.mp h).2⟩
    · intro h; exact mem_filter.mpr ⟨full h,(mem_filter.mp h).2⟩
  have total : deg D p=order P L+1 := by rw [deg,eq,cpen]
  have mu (l : L) (hl : l∈pen p) :
      S.card%3=(order P L+1+(sec S l-1))%3 := by
    have pl := (mem_filter.mp hl).2
    have ld := full hl
    have sj : sec S l=2 ∨ sec S l=3 := (mem_filter.mp ld).2
    obtain ⟨x,hx,one⟩ : ∃ x∈exterior S l, deg D x=1 := by
      by_contra! none
      have point (x) (hx : x∈pts l) : 1+(if x∉S then 1 else 0)+
          (if x=p then order P L-1 else 0) ≤ deg D x := by
        have xl := (mem_filter.mp hx).2
        have ge := deg_positive ld xl
        by_cases xp : x=p
        · subst x
          split_ifs <;> omega
        · rw [if_neg xp]
          by_cases xs : x∈S
          · simp [xs]; omega
          · have ex : x∈exterior S l := mem_filter.mpr ⟨hx,xs⟩
            have nn:=none x ex
            simp [xs]; omega
      have sum := Finset.sum_le_sum (s:=pts l) point
      have pc : p∈(pts l : Finset P) := mem_filter.mpr ⟨mem_univ _,pl⟩
      simp only [sum_add_distrib,←card_filter,Finset.sum_ite_eq',if_pos pc,sum_const,smul_eq_mul,
        Nat.mul_one,cpts,line_incidence,if_pos ld,size] at sum
      change _+(exterior S l).card+_≤_ at sum
      have := ext_card S l
      omega
    have xs := (mem_filter.mp hx).2
    have xl := (mem_filter.mp (mem_filter.mp hx).1).2
    have elt : l∈through D x := mem_filter.mpr ⟨ld,xl⟩
    have uniq (l' : L) (h : l'∈through D x) : l'=l := card_le_one_iff.mp one.le h elt
    have tok:=token S lo hi xs (sec S l) sj (fun l' hh=>uniq l' hh ▸ rfl)
    change S.card%3=(order P L+1+(sec S l-1)*deg D x)%3 at tok
    simpa [one] using tok
  have pne : (pen p : Finset L).Nonempty := card_pos.mp (by rw [cpen]; omega)
  obtain ⟨l,hl⟩:=pne
  have ll : sec S l=2 ∨ sec S l=3 := (mem_filter.mp (full hl)).2
  have same (l' : L) (hl' : l'∈pen p) : sec S l'=sec S l := by
    have :=mu l hl; have :=mu l' hl'
    have h : sec S l'=2 ∨ sec S l'=3 := (mem_filter.mp (full hl')).2
    omega
  have eqk:=Finset.sum_congr rfl same
  rw [pencil_sum,sum_const,cpen,smul_eq_mul] at eqk
  have ident:=defect_identity S lo hi
  change _+8*(D.card:ℤ)=_ at ident
  rw [size] at ident; push_cast at ident
  have large : 11≤(order P L:ℤ) := by exact_mod_cast hq
  have sj' : (j:ℤ)+3≤order P L := by exact_mod_cast small
  have qq : 11*(order P L:ℤ)≤(order P L:ℤ)^2 := by
    nlinarith [mul_nonneg (by omega : (0:ℤ)≤(order P L:ℤ)-11) (show (0:ℤ)≤order P L by positivity)]
  rcases ll with e|e <;> rw [e] at eqk <;> split_ifs at eqk <;> push_cast at * <;>
    zify at eqk <;> nlinarith [congrArg (fun x : ℤ => x^2) eqk]

end
end BlockingFour

namespace BlockingFour
open Configuration ProjectivePlane Finset
open scoped Classical
noncomputable section
variable {P L : Type*} [Membership P L] [Fintype P] [Fintype L] [ProjectivePlane P L]

lemma generalized_cover (S : Finset P) (D : Finset L) (j : ℕ) (size : D.card=order P L+j)
    (notfull : ∀ p : P, ¬ (pen p : Finset L) ⊆ D)
    (hi : ∀ l : L, sec S l≤4) (cover : ∀ p∉S, 1≤deg D p) :
    D.card*(D.card-1)+(j+4)*(Fintype.card P-S.card) ≤ (j+4)*(D.card*(order P L+1)) := by
  classical
  have modest (p : P) : deg D p ≤ j+4 := by
    obtain ⟨l,hl,ld⟩ : ∃ l ∈ (pen p : Finset L), l∉D := by
      by_contra! no
      have sub : (pen p : Finset L) ⊆ D := fun l hl => no l hl
      exact notfull p sub
    have pl : p∈l := (mem_filter.mp hl).2
    have mem : p∈(pts l : Finset P) := mem_filter.mpr ⟨mem_univ _,pl⟩
    have point (x : P) : (if x∉S then 1 else 0)+(if x=p then deg D p-1 else 0) ≤ deg D x := by
      by_cases xp : x=p
      · subst x; by_cases ps : p∈S
        · simp [ps]
        · have h:=cover p ps; simp [ps]; omega
      · by_cases xs : x∈S <;> simp [xs,xp] <;> exact cover _ xs
    have tot:=Finset.sum_le_sum (s:=pts l) (fun x _ => point x)
    have line := line_incidence (P:=P) D l
    rw [if_neg ld,size,Nat.add_zero] at line
    simp only [sum_add_distrib,←card_filter,Finset.sum_ite_eq',if_pos mem,line] at tot
    change (exterior S l).card + _ ≤ _ at tot
    have := ext_card S l; have := hi l
    omega
  have one (p : P) : deg D p*(deg D p-1)+(j+4)*(if p∉S then 1 else 0) ≤ (j+4)*deg D p := by
    have h:=modest p
    by_cases ps : p∈S
    · simp only [ps,not_true_eq_false,if_false,Nat.mul_zero,Nat.add_zero]
      exact Nat.mul_le_mul (by omega) (show deg D p-1 ≤ deg D p by omega)
    · have h' := cover p ps
      simp only [ps,not_false_eq_true,if_true,Nat.mul_one]
      have a : deg D p-1+1=deg D p := by omega
      nlinarith [Nat.mul_le_mul_right (deg D p-1) h,congrArg (fun z : ℕ => (j+4)*z) a]
  have all:=Finset.sum_le_sum (s:=univ) (fun p _=>one p)
  have sumD : (∑ p : P, deg D p)=D.card*(order P L+1) := by
    have dual := (moments (P:=Dual L) (L:=Dual P) D).1
    rw [Configuration.ProjectivePlane.Dual.order] at dual
    exact dual
  have co : ((univ : Finset P).filter (fun p => p∉S)).card=Fintype.card P-S.card := by
    have e : ((univ : Finset P).filter (fun p => p∉S)) = univ \ S := by ext x; simp
    simp [e,card_sdiff_of_subset]
  simpa only [sum_add_distrib,←Finset.mul_sum,←card_filter,sum_deg_pairs,sumD,co] using all


/-- If d=q+j is positive, then q ≤ j²+7j+13. In particular j is at least
(sqrt(4q−3)−7)/2. -/
theorem defect_excess (S : Finset P) (j : ℕ) (hq : 11≤order P L)
    (lo : ∀ l : L, 1 ≤ sec S l) (hi : ∀ l : L, sec S l≤4)
    (size : (defects S : Finset L).card=order P L+j) :
    order P L ≤ j*j+7*j+13 := by
  classical
  by_cases small : j+3≤order P L
  · by_cases r : S.card%3=(order P L+1)%3
    · have := residue_defect_bound S (by omega) lo hi r (by omega)
      omega
    have cover (p : P) (ps : p∉S) : 1≤deg (defects S : Finset L) p := by
      have h:=joint_deg (L:=L) S p
      have e:=mixed_pencil S p lo hi
      rw [if_neg ps,Nat.add_zero] at e
      omega
    have c:=generalized_cover S (defects S : Finset L) j size
      (pencil_not_full S j hq small lo hi size) hi cover
    have b:=S.card_le_univ
    rw [card_points P L] at b c
    rw [size] at c
    obtain ⟨l,_⟩ := tangent_exists S (by omega) lo hi
    obtain ⟨p,hp⟩ := Finset.card_pos.mp (lo l)
    have upper := Finset.sum_le_sum (s:=pen p) (fun m _ => hi m)
    rw [pencil_sum,if_pos (mem_filter.mp hp).1,sum_const,cpen,smul_eq_mul] at upper
    have kbound : S.card ≤ 3*order P L+4 := by omega
    let q := order P L
    have ce : (q+j)*(q+j-1) ≤ (j+4)*((j+3)*(q+1)) := by
      have he := congrArg (fun z : ℕ => (j+4)*z) (Nat.sub_add_cancel b)
      have kk := Nat.mul_le_mul_left (j+4) kbound
      dsimp [q]
      nlinarith only [he,kk,c]
    have prod : q*(q-1) ≤ (q+j)*(q+j-1) := Nat.mul_le_mul (by omega) (by omega)
    have pp : (q-1)*(q+1) ≤ (j+4)*((j+3)*(q+1)) := by
      have hh : q-1+1=q := by dsimp [q]; omega
      have zz := congrArg (fun x : ℕ => (q-1)*x) hh
      have exactBound : (q-2)*(q+1)+2=q*(q-1) := by
        have h' : q-2+2=q := by dsimp [q]; omega
        nlinarith [congrArg (fun x : ℕ => q*x) h',congrArg (fun x : ℕ => q*x) hh]
      by_contra! opp
      have cand : (j+4)*(j+3)≤q-2 := by
        by_contra! hn
        have e := Nat.mul_le_mul_right (q+1) (show q-1≤(j+4)*(j+3) by omega)
        nlinarith
      nlinarith [Nat.mul_le_mul_right (q+1) cand]
    rw [←Nat.mul_assoc] at pp
    have zz:=Nat.le_of_mul_le_mul_right pp (show 0<q+1 by omega)
    change q≤_
    nlinarith [show q-1+1=q by dsimp [q]; omega]
  · omega
end
end BlockingFour

namespace BlockingFour
open Configuration ProjectivePlane Finset
variable {P L : Type*} [Membership P L] [Fintype P] [Fintype L] [ProjectivePlane P L]
/-- Positive defect has a square-root excess over the order of the plane. -/
theorem positive_defect_growth (S : Finset P) (hq : 11≤order P L)
    (lo : ∀ l : L, 1 ≤ sec S l) (hi : ∀ l : L, sec S l≤4) (ne : (defects S : Finset L)≠∅) :
    ∃ j : ℕ, 1≤j ∧ (defects S : Finset L).card=order P L+j ∧ order P L≤j*j+7*j+13 := by
  have g:=strict_gap S hq lo hi ne
  let j := (defects S : Finset L).card-order P L
  have size : (defects S : Finset L).card=order P L+j := by dsimp [j]; omega
  exact ⟨j,by omega,size,defect_excess S j hq lo hi size⟩
end BlockingFour
#print axioms BlockingFour.strict_gap
#print axioms BlockingFour.residue_defect_bound
#print axioms BlockingFour.positive_defect_growth
