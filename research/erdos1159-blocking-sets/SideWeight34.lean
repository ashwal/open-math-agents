import BlockingFourOrder13
/-! On each two-secant, a nonnegative integral excess has the same small total. -/
namespace BlockingFour
open Configuration ProjectivePlane Finset
open scoped Classical
noncomputable section
variable {P L : Type*} [Membership P L] [Fintype P] [Fintype L] [ProjectivePlane P L]

def sideWeight34 (S : Finset P) (p : P) : ℕ :=
  (deg (linesOf S 3 : Finset L) p+2*deg (linesOf S 2 : Finset L) p+(if p∈S then 1 else 0)-4)/3

theorem sideWeight34_sum (S : Finset P) (hq : order P L=13) (hk : S.card=34)
    (lo : ∀ l : L, 1 ≤ sec S l) (hi : ∀ l : L, sec S l≤4)
    (l : L) (ls : sec S l=2) :
    3*(∑ p ∈ (pts l : Finset P), sideWeight34 (L:=L) S p)+3=(linesOf S 2 : Finset L).card := by
  classical
  let B : Finset L := linesOf S 2
  let C : Finset L := linesOf S 3
  have lb : l∈B := mem_filter.mpr ⟨mem_univ _,ls⟩
  have lc : l∉C := fun h => by have t:sec S l=3:=(mem_filter.mp h).2; omega
  have kp:=defect_identity S lo hi
  rw [defect_split,hq,hk] at kp
  change (2*(34:ℤ)-4*13-5)^2+8*((B.card+C.card:ℕ):ℤ)=24*13+9 at kp
  have bc : B.card+C.card=25 := by omega
  have row (p) (hp : p ∈ pts l) :
      3*sideWeight34 (L:=L) S p+4=deg C p+2*deg B p+(if p∈S then 1 else 0) := by
    have pos:=deg_positive lb (mem_filter.mp hp).2
    have e:=mixed_pencil S p lo hi
    rw [hk,hq] at e
    change _=14+deg B p+2*deg C p+_ at e
    change 3*((deg C p+2*deg B p+(if p∈S then 1 else 0)-4)/3)+4=_
    by_cases ps:p∈S <;> simp [ps] at e ⊢ <;> omega
  have is : (∑ x ∈ (pts l : Finset P), (if x∈S then 1 else 0))=2 := by
    rw [←card_filter]
    have f:(pts l).filter (·∈S)=S.filter (·∈l) := by ext x; simp [pts,and_comm]
    simpa [f,sec] using ls
  have eq:=Finset.sum_congr rfl row
  simp only [sum_add_distrib,←Finset.mul_sum,is,sum_const,smul_eq_mul,cpts,line_incidence,if_pos lb,if_neg lc,hq] at eq
  change _=B.card
  omega
end
end BlockingFour
