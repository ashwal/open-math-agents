import SideWeight34
/-! An exact incidence budget for nine bisecants of a size-34 blocker. -/

namespace BlockingFour
open Configuration ProjectivePlane Finset
open scoped Classical
noncomputable section
variable {P L : Type*} [Membership P L] [Fintype P] [Fintype L] [ProjectivePlane P L]

/-- Baseline charge of a point of given bisecant multiplicity. -/
def nineBase (a : ℕ) : ℕ := if a=3 then 2 else if a=4 then 5 else if a=5 then 8 else 0
/-- Additional charge paid by a marked point. Exterior points instead pay b/3. -/
def nineMarked (a : ℕ) : ℕ := if a=5 then 2 else if 2≤a then 1 else 0

theorem nine_budget34 (S : Finset P) (hq : order P L=13) (hk : S.card=34)
    (lo : ∀ l : L, 1 ≤ sec S l) (hi : ∀ l : L, sec S l≤4)
    (hb : (linesOf S 2 : Finset L).card=9) :
    (∀ p : P, deg (linesOf S 2 : Finset L) p ≤ 5) ∧
    (∑ p : P, (nineBase (deg (linesOf S 2 : Finset L) p) +
      if p∈S then nineMarked (deg (linesOf S 2 : Finset L) p)
      else deg (linesOf S 3 : Finset L) p / 3))=9 := by
  classical
  let B : Finset L := linesOf S 2
  let C : Finset L := linesOf S 3
  change B.card=9 at hb
  have kd:=defect_identity S lo hi
  rw [defect_split,hq,hk] at kd
  change (2*(34:ℤ)-4*13-5)^2+8*((B.card+C.card:ℕ):ℤ)=24*13+9 at kd
  have hc : C.card=16 := by omega
  have pencil (p : P) := mixed_pencil S p lo hi
  have mx (p : P) : deg B p≤5 := by
    by_contra! h
    have pos : 0<(through B p).card := by change 0<deg B p; omega
    obtain ⟨l,hl⟩:=card_pos.mp pos
    obtain ⟨lb,pl⟩:=mem_filter.mp hl
    have ls : sec S l=2 := (mem_filter.mp lb).2
    have sw:=sideWeight34_sum S hq hk lo hi l ls
    have le : sideWeight34 (L:=L) S p≤∑ x∈pts l, sideWeight34 (L:=L) S x :=
      single_le_sum (f:=sideWeight34 (L:=L) S) (fun _ _ => Nat.zero_le _) (mem_filter.mpr ⟨mem_univ _,pl⟩)
    change 3*_+3=B.card at sw
    change (deg C p+2*deg B p+(if p∈S then 1 else 0)-4)/3≤_ at le
    have e:=pencil p
    rw [hq,hk] at e
    change _=14+deg B p+2*deg C p+_ at e
    by_cases hp:p∈S <;> simp [hp] at e le <;> omega
  let z (p : P) := nineBase (deg B p)+(if p∈S then nineMarked (deg B p) else deg C p/3)
  have row (p : P) : 6*z p + (if p∉S then 2 else 0) + 2*(if p∉S then deg B p else 0)=
      3*(deg B p*(deg B p-1))+2*(if p∉S then deg C p else 0) := by
    have e:=pencil p
    rw [hq,hk] at e
    change _=14+deg B p+2*deg C p+_ at e
    have m:=mx p
    dsimp [z,nineBase,nineMarked]
    by_cases hp:p∈S <;> simp [hp] at e ⊢ <;> interval_cases k : deg B p <;> simp at e ⊢ <;> omega
  have out (f : P → ℕ) : (∑ p : P, if p∉S then f p else 0)=∑ p ∈ (univ \ S), f p := by
    rw [←sum_filter]
    congr 1
    ext p
    simp
  have ae:=sum_deg_outside (L:=L) S 2
  have be:=sum_deg_outside (L:=L) S 3
  change (∑ p ∈ (univ \ S), deg B p)=B.card*(order P L+1-2) at ae
  change (∑ p ∈ (univ \ S), deg C p)=C.card*(order P L+1-3) at be
  rw [hq,hb] at ae
  rw [hq,hc] at be
  have ptsN : (univ \ S).card=149 := by
    rw [card_sdiff_of_subset (subset_univ _),card_univ,card_points P L,hq,hk]
    decide
  have pair:=sum_deg_pairs (P:=P) B
  rw [hb] at pair
  have sum:=Finset.sum_congr (s₁:=(univ : Finset P)) rfl (fun p _ => row p)
  simp only [sum_add_distrib,←Finset.mul_sum,out,ae,be,pair,sum_const,smul_eq_mul,ptsN] at sum
  exact ⟨mx,by change (∑ p : P, z p)=9; omega⟩

theorem nine_concurrences34 (S : Finset P) (hq : order P L=13) (hk : S.card=34)
    (lo : ∀ l : L, 1 ≤ sec S l) (hi : ∀ l : L, sec S l≤4)
    (hb : (linesOf S 2 : Finset L).card=9) :
    let n := fun j : ℕ => (univ.filter fun p : P => deg (linesOf S 2 : Finset L) p=j).card
    2*n 3 + 5*n 4 + 8*n 5 ≤ 9 := by
  classical
  let a := deg (linesOf S 2 : Finset L)
  have budget := (nine_budget34 S hq hk lo hi hb).2
  have split (p : P) : nineBase (a p)=
      2*(if a p=3 then 1 else 0)+5*(if a p=4 then 1 else 0)+8*(if a p=5 then 1 else 0) := by
    unfold nineBase
    split_ifs <;> omega
  have sum:=Finset.sum_congr (s₁:=(univ : Finset P)) rfl (fun p _ => split p)
  simp only [sum_add_distrib,←Finset.mul_sum,←card_filter] at sum
  rw [sum_add_distrib] at budget
  dsimp only
  dsimp only [a] at sum
  omega

end
end BlockingFour
