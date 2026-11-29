import BlockingFourOrder13
/-! A second-moment identity for signed pencil weights at the size-34 boundary. -/

namespace BlockingFour
open Configuration ProjectivePlane Finset
open scoped Classical
noncomputable section
variable {P L : Type*} [Membership P L] [Fintype P] [Fintype L] [ProjectivePlane P L]

def charge34 (S : Finset P) (p : P) : ℕ :=
  (deg (linesOf S 3 : Finset L) p + 2*deg (linesOf S 2 : Finset L) p +
    (if p∈S then 1 else 0) - 1)/3

theorem moment_charge34 (S : Finset P) (hq : order P L=13) (hk : S.card=34)
    (lo : ∀ l : L, 1 ≤ sec S l) (hi : ∀ l : L, sec S l≤4) :
    9*(∑ p : P, charge34 (L:=L) S p*(charge34 (L:=L) S p-1))+54 =
      (linesOf S 2 : Finset L).card^2+21*(linesOf S 2 : Finset L).card := by
  classical
  let B : Finset L := linesOf S 2
  let C : Finset L := linesOf S 3
  let X (p : P) := deg C p+2*deg B p
  let v := charge34 (L:=L) S
  change 9*(∑ p : P, v p*(v p-1))+54=B.card^2+21*B.card
  have kd:=defect_identity S lo hi
  rw [defect_split,hq,hk] at kd
  change (2*(34:ℤ)-4*13-5)^2+8*((B.card+C.card:ℕ):ℤ)=24*13+9 at kd
  have bc : B.card+C.card=25 := by omega
  have dm (J : Finset L) : (∑ p : P, deg J p)=J.card*14 ∧
      (∑ p : P, (deg J p)^2)=J.card*(J.card+13) := by
    have h:=moments (P:=Dual L) (L:=Dual P) J
    rw [Configuration.ProjectivePlane.Dual.order,hq] at h
    exact h
  have dis : Disjoint B C := by
    apply Finset.disjoint_left.mpr
    intro l hl hm
    have h : sec S l=2 := (mem_filter.mp hl).2
    have k : sec S l=3 := (mem_filter.mp hm).2
    omega
  have degU (p : P) : deg (B∪C) p=deg B p+deg C p := by
    change ((B∪C).filter (fun l => p∈l)).card=_
    rw [filter_union,card_union_of_disjoint (dis.mono (filter_subset _ _) (filter_subset _ _))]
    rfl
  have sqp (p : P) : X p^2+(deg C p)^2=2*(deg (B∪C) p)^2+2*(deg B p)^2 := by
    rw [degU]; dsimp [X];ring
  have sq:=Finset.sum_congr (s₁:=(univ : Finset P)) rfl (fun p _ => sqp p)
  simp only [sum_add_distrib,←Finset.mul_sum,(dm _).2,card_union_of_disjoint dis,bc] at sq
  have sumX : (∑ p : P, X p)= C.card*14+2*(B.card*14) := by
    simp only [X,sum_add_distrib,←Finset.mul_sum,(dm _).1]
  have inside : (∑ p : P, if p∈S then X p else 0)=3*C.card+4*B.card := by
    rw [←sum_filter]
    have u : univ.filter (fun p => p∈S)=S := by ext; simp
    rw [u]
    have a:=sum_deg_inside (L:=L) S 2
    have b:=sum_deg_inside (L:=L) S 3
    change (∑ p ∈ S, deg B p)=_ at a
    change (∑ p ∈ S, deg C p)=_ at b
    simp only [X,sum_add_distrib,←Finset.mul_sum,a,b]
    dsimp [B,C];ring
  have cardS : (∑ p : P, if p∈S then 1 else 0)=34 := by simpa [←card_filter] using hk
  have point (p : P) : 9*(v p*(v p-1))+5*X p+4*(if p∈S then 1 else 0)=
      X p^2+4+2*(if p∈S then X p else 0) := by
    have eq:=mixed_pencil S p lo hi
    rw [hq,hk] at eq
    change _=14+deg B p+2*deg C p+_ at eq
    have e : 3*v p+1=X p+(if p∈S then 1 else 0) := by
      dsimp [X,v,charge34]
      change 3*((deg C p+2*deg B p+(if p∈S then 1 else 0)-1)/3)+1=_
      by_cases h:p∈S <;> simp [h] at * <;> omega
    by_cases h:p∈S <;> simp [h] at e ⊢ <;> cases hv : v p with
    | zero => simp [hv] at e ⊢; nlinarith [congrArg (fun n : ℕ => n^2) e]
    | succ t =>
      rw [hv] at e
      simp only [Nat.add_sub_cancel]
      nlinarith [congrArg (fun n : ℕ => n^2) e]
  have sum:=Finset.sum_congr (s₁:=(univ : Finset P)) rfl (fun p _ => point p)
  simp only [sum_add_distrib,←Finset.mul_sum,cardS,inside,sumX,sum_const,smul_eq_mul,card_univ,card_points P L,hq] at sum
  zify at bc sq sum ⊢
  have c : (C.card:ℤ)=25-B.card := by omega
  rw [c] at sq sum
  nlinarith

theorem binomial_charge34 (S : Finset P) (hq : order P L=13) (hk : S.card=34)
    (lo : ∀ l : L, 1 ≤ sec S l) (hi : ∀ l : L, sec S l≤4) :
    18*(∑ p : P, (charge34 (L:=L) S p).choose 2)+54 =
      (linesOf S 2 : Finset L).card^2+21*(linesOf S 2 : Finset L).card := by
  have h:=moment_charge34 S hq hk lo hi
  have falling (n : ℕ) : n*(n-1)=2*n.choose 2 := by
    simpa [Nat.descFactorial,Nat.factorial,Nat.mul_comm] using Nat.descFactorial_eq_factorial_mul_choose n 2
  simp only [falling,←Finset.mul_sum] at h
  omega

end
end BlockingFour
