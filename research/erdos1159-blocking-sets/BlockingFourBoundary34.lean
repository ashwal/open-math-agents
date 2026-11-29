import BlockingFourOrder13
/-! A residue reconstruction for the size-34 boundary and its three-bisecant case. -/

namespace BlockingFour
open Configuration ProjectivePlane Finset
open scoped Classical
noncomputable section
variable {P L : Type*} [Membership P L] [Fintype P] [Fintype L] [ProjectivePlane P L]

theorem reconstruct34 (B C : Finset L) (S : Finset P) (hq : order P L=13)
    (hk : S.card=34) (dis : Disjoint B C) (cards : B.card+C.card=25) (modB : B.card%3=0)
    (pt : ∀ p : P, ((deg C p:ℤ)-(deg B p:ℤ))%3=(if p∈S then 0 else 1)) :
    ∀ l : L, (l∈B → sec S l=2) ∧ (l∈C → sec S l=3) ∧
      (l∉B → l∉C → (sec S l=1 ∨ sec S l=4)) := by
  classical
  have ssum (l : L) (T : Finset P) :
      (∑ x ∈ (pts l : Finset P), (if x∈T then (1:ℤ) else 0))=(sec T l:ℤ) := by
    rw [←Finset.sum_filter]
    have e : ((pts l).filter (·∈T))=T.filter (fun x => x∈l) := by ext x; simp [pts,and_comm]
    simp [e,sec]
  have res (l : L) : (sec S l:ℤ)%3=(1+(if l∈B then 1 else 0)-(if l∈C then 1 else 0):ℤ)%3 := by
    have dv (p : P) : 3 ∣ (if p∈S then (1:ℤ) else 0)-1-(deg B p:ℤ)+(deg C p:ℤ) := by
      have :=pt p; by_cases h : p∈S <;> simp [h] at * <;> omega
    have agg:=Finset.dvd_sum (s:=pts l) (fun p _ => dv p)
    have count (T : Finset L) : (∑ x ∈ (pts l : Finset P), (deg T x:ℤ))=
        (T.card:ℤ)+(if l∈T then 13 else 0) := by
      have h:=line_incidence (P:=P) T l
      rw [hq] at h
      split_ifs at * <;> exact_mod_cast h
    simp only [Finset.sum_add_distrib,Finset.sum_sub_distrib,count,ssum,sum_const,smul_eq_mul,cpts,hq] at agg
    split_ifs at * <;> norm_num at agg ⊢ <;> omega
  let f (l : L) : ℤ := (sec S l:ℤ)^2-5*(sec S l:ℤ)+4+
    2*((if l∈B then 1 else 0)+(if l∈C then 1 else 0))
  have small (l : L) : sec S l≤14 := by
    have x:=ext_card S l; rw [hq] at x; omega
  have pos (l : L) : 0≤f l := by
    have h:=res l
    have mx:=small l
    have no : l∈B → l∉C := fun hl => Finset.disjoint_left.mp dis hl
    unfold f
    by_cases a : l∈B <;> by_cases b : l∈C <;> simp [a,b] at * <;>
      interval_cases e : sec S l <;> norm_num at *
  obtain ⟨a,b⟩:=moments (L:=L) S
  rw [hq,hk] at a b
  have aa : (∑ l : L, (sec S l:ℤ))=476 := by exact_mod_cast a
  have bb : (∑ l : L, (sec S l:ℤ)^2)=1598 := by exact_mod_cast b
  have ic (T : Finset L) : (∑ l : L, if l∈T then (1:ℤ) else 0)=(T.card:ℤ) := by
    rw [←sum_filter]; simp
  have zero : (∑ l : L, f l)=0 := by
    simp only [f,sum_add_distrib,sum_sub_distrib,←Finset.mul_sum,aa,bb,ic,sum_const,card_univ,nsmul_eq_mul,
      card_lines P L,hq]
    omega
  have each := (Finset.sum_eq_zero_iff_of_nonneg (s:=univ) (fun l _ => pos l)).mp zero
  intro l
  have h:=each l (mem_univ _)
  have no : l∈B → l∉C := fun hl => Finset.disjoint_left.mp dis hl
  have mx:=small l
  have rr:=res l
  unfold f at h
  by_cases a : l∈B <;> by_cases b : l∈C <;> simp [a,b] at * <;>
    interval_cases e : sec S l <;> norm_num at *
end
end BlockingFour

namespace BlockingFour
open Configuration ProjectivePlane Finset
open scoped Classical
noncomputable section
variable {P L : Type*} [Membership P L] [Fintype P] [Fintype L] [ProjectivePlane P L]

theorem residue_iff34 (S : Finset P) (hq : order P L=13) (hk : S.card=34) :
    (∀ l : L, 1 ≤ sec S l ∧ sec S l≤4) ↔
      ∃ B C : Finset L, Disjoint B C ∧ B.card+C.card=25 ∧ B.card%3=0 ∧
        ∀ p : P, ((deg C p:ℤ)-(deg B p:ℤ))%3=(if p∈S then 0 else 1) := by
  classical
  constructor
  · intro block
    have lo (l : L) := (block l).1
    have hi (l : L) := (block l).2
    let B : Finset L := linesOf S 2
    let C : Finset L := linesOf S 3
    have k:=defect_identity S lo hi
    rw [defect_split,hq,hk] at k
    change (2*(34:ℤ)-4*13-5)^2+8*((B.card+C.card:ℕ):ℤ)=24*13+9 at k
    have bc : B.card+C.card=25 := by omega
    have v:=secant_total S lo hi
    rw [card_lines P L,hq,hk] at v
    change 476=183+B.card+2*C.card+3*_ at v
    refine ⟨B,C,?_,bc,by omega,?_⟩
    · apply Finset.disjoint_left.mpr
      intro l a b
      have aa : sec S l=2 := (mem_filter.mp a).2
      have bb : sec S l=3 := (mem_filter.mp b).2
      omega
    · intro p
      have h:=mixed_pencil S p lo hi
      rw [hq,hk] at h
      change _=14+deg B p+2*deg C p+_ at h
      split_ifs at * <;> omega
  · rintro ⟨B,C,d,c,m,h⟩ l
    have r:=reconstruct34 B C S hq hk d c m h l
    by_cases lb:l∈B <;> by_cases lc:l∈C <;> simp [lb,lc] at r <;> omega
end
end BlockingFour

namespace BlockingFour
open Configuration ProjectivePlane Finset
open scoped Classical
noncomputable section
variable {P L : Type*} [Membership P L] [Fintype P] [Fintype L] [ProjectivePlane P L]
theorem side_pencils34 (S : Finset P) (hq : order P L=13) (hk : S.card=34)
    (lo : ∀ l : L, 1≤ sec S l) (hi : ∀ l : L, sec S l≤4)
    (bc : (linesOf S 2 : Finset L).card=3) (cc : (linesOf S 3 : Finset L).card=22)
    (p : P) (on : 0<deg (linesOf S 2 : Finset L) p) :
    (p∈S → deg (linesOf S 2 : Finset L) p=1 ∧ deg (linesOf S 3 : Finset L) p=1) ∧
    (p∉S → (deg (linesOf S 2 : Finset L) p=1 ∧ deg (linesOf S 3 : Finset L) p=2) ∨
      (deg (linesOf S 2 : Finset L) p=2 ∧ deg (linesOf S 3 : Finset L) p=0)) := by
  classical
  let B : Finset L := linesOf S 2
  let C : Finset L := linesOf S 3
  change 0<(through B p).card at on
  obtain ⟨l,hl⟩ := Finset.card_pos.mp on
  obtain ⟨lb,pl⟩ := mem_filter.mp hl
  have ls : sec S l=2 := (mem_filter.mp lb).2
  have lc : l∉C := fun h => by have t:sec S l=3:=(mem_filter.mp h).2; omega
  have bound (x) (hx : x∈pts l) : 4 ≤ deg C x+2*deg B x+(if x∈S then 1 else 0) := by
    have pos:=deg_positive lb (mem_filter.mp hx).2
    have e:=mixed_pencil S x lo hi
    rw [hk,hq] at e
    change _=14+deg B x+2*deg C x+_ at e
    by_cases xs : x∈S <;> simp [xs] at * <;> omega
  have is : (∑ x ∈ (pts l : Finset P), (if x∈S then 1 else 0))=2 := by
    rw [←card_filter]
    have f:(pts l).filter (·∈S)=S.filter (·∈l) := by ext x; simp [pts,and_comm]
    simpa [f,sec] using ls
  have fsum : (∑ x ∈ (pts l : Finset P), 4) = ∑ x ∈ pts l, (deg C x+2*deg B x+(if x∈S then 1 else 0)) := by
    simp only [sum_add_distrib,←Finset.mul_sum,is,line_incidence,if_pos lb,if_neg lc,hq,sum_const,cpts,smul_eq_mul]
    change 14*4= (linesOf S 3 : Finset L).card+0+2*((linesOf S 2 : Finset L).card+13)+2
    omega
  have mem : p∈(pts l : Finset P) := mem_filter.mpr ⟨mem_univ _,pl⟩
  have eq : 4=deg C p+2*deg B p+(if p∈S then 1 else 0) := by
    by_contra! ne
    have strict := Finset.sum_lt_sum bound ⟨p,mem,lt_of_le_of_ne (bound p mem) ne⟩
    omega
  have ap:=deg_positive lb pl
  change (p∈S → deg B p=1 ∧ deg C p=1) ∧ (p∉S → _)
  change 4=deg C p+2*deg B p+(if p∈S then 1 else 0) at eq
  change (p∈S → deg B p=1 ∧ deg C p=1) ∧ (p∉S → (deg B p=1 ∧ deg C p=2) ∨ (deg B p=2 ∧ deg C p=0))
  by_cases ps:p∈S <;> simp [ps] at eq ⊢ <;> omega
end
end BlockingFour

namespace BlockingFour
open Configuration ProjectivePlane Finset
open scoped Classical
noncomputable section
variable {P L : Type*} [Membership P L] [Fintype P] [Fintype L] [ProjectivePlane P L]

theorem exceptional34 (S : Finset P) (hq : order P L=13) (hk : S.card=34)
    (lo : ∀ l : L, 1 ≤ sec S l) (hi : ∀ l : L, sec S l≤4)
    (bc : (linesOf S 2 : Finset L).card=3) (cc : (linesOf S 3 : Finset L).card=22) :
    (∃! p : P, 6≤deg (linesOf S 3 : Finset L) p) ∧
    ∀ p : P, deg (linesOf S 3 : Finset L) p≤7 := by
  classical
  let B : Finset L := linesOf S 2
  let C : Finset L := linesOf S 3
  let g (p : P) := ((deg C p / 3)*((deg C p / 3)-1))/2
  let U := univ \ S
  have eqp (p : P) := mixed_pencil S p lo hi
  have row (p : P) : 18*g p+4*(deg B p*(deg B p-1))+2*deg C p+2*(if p∈U then deg C p else 0) =
      deg C p*(deg C p-1)+4*(if p∈U then 1 else 0)+2*deg B p := by
    have e:=eqp p
    rw [hk,hq] at e
    change _=14+deg B p+2*deg C p+_ at e
    by_cases on : 0<deg B p
    · have t:=side_pencils34 S hq hk lo hi bc cc p on
      change (p∈S → deg B p=1 ∧ deg C p=1) ∧ (p∉S → _ ) at t
      by_cases ps : p∈S
      · obtain ⟨a,b⟩:=t.1 ps
        simp [U,ps,a,b,g]
      · rcases t.2 ps with ⟨a,b⟩|⟨a,b⟩ <;>
          change deg B p=_ at a <;> change deg C p=_ at b <;> simp [U,ps,a,b,g]
    · have a : deg B p=0 := by omega
      have rng : deg C p≤16 := by split_ifs at e <;> omega
      by_cases ps : p∈S <;> simp [U,ps,a,g] at e ⊢ <;>
        interval_cases b : deg C p <;> first | decide | omega
  have agg := Finset.sum_congr (s₁:=(univ : Finset P)) rfl (fun p _=>row p)
  have total (T : Finset L) : (∑ p : P, deg T p)=T.card*14 := by
    have h := (moments (P:=Dual L) (L:=Dual P) T).1
    rw [Configuration.ProjectivePlane.Dual.order,hq] at h
    exact h
  have cout : (∑ p : P, if p∈U then deg C p else 0)=242 := by
    rw [←sum_filter]; simp only [filter_mem_eq_inter,univ_inter]
    have h:=sum_deg_outside (L:=L) S 3
    rw [hq,cc] at h; exact h
  have nout : (∑ p : P, if p∈U then 1 else 0)=149 := by
    rw [←card_filter]; simp only [filter_mem_eq_inter,univ_inter]; simp [U,card_sdiff_of_subset,card_points P L,hq,hk]
  change B.card=3 at bc
  change C.card=22 at cc
  simp only [sum_add_distrib,←Finset.mul_sum,total,sum_deg_pairs,cout,nout,bc,cc] at agg
  have one : (∑ p : P, g p)=1 := by omega
  have max (p : P) : g p≤1 := by simpa [one] using (Finset.single_le_sum (f:=g) (fun x _ => Nat.zero_le _) (mem_univ p))
  have possible (p : P) : deg C p≤7 ∧ (g p=1 ↔ 6≤deg C p) := by
    have e:=eqp p
    rw [hk,hq] at e
    change _=14+deg B p+2*deg C p+_ at e
    have h:=max p
    have rng : deg C p≤16 := by split_ifs at e <;> omega
    have no8 : deg C p≠8 := by
      intro eight
      by_cases ap : 0<deg B p
      · have t:=side_pencils34 S hq hk lo hi bc cc p ap
        change (p∈S → deg B p=1 ∧ deg C p=1) ∧ (p∉S → (deg B p=1 ∧ deg C p=2) ∨ (deg B p=2 ∧ deg C p=0)) at t
        by_cases ps:p∈S <;> simp [ps,eight] at t
      · split_ifs at e <;> omega
    unfold g at h ⊢
    interval_cases b : deg C p <;> norm_num at * <;> omega
  have cnt : ((univ : Finset P).filter (fun p=>6≤deg C p)).card=1 := by
    rw [card_filter,←one]
    apply sum_congr rfl
    intro p _
    have h:=possible p
    have hh:=max p
    split_ifs <;> omega
  obtain ⟨p,hp⟩:=card_eq_one.mp cnt
  constructor
  · refine ⟨p,?_,?_⟩
    · have mem : p∈((univ : Finset P).filter (fun x=>6≤deg C x)) := hp ▸ mem_singleton_self _
      exact (mem_filter.mp mem).2
    · intro y hy
      have mem : y∈((univ : Finset P).filter (fun x=>6≤deg C x)) := mem_filter.mpr ⟨mem_univ _,hy⟩
      rw [hp] at mem
      exact mem_singleton.mp mem
  · exact fun p=>(possible p).1
end
end BlockingFour
