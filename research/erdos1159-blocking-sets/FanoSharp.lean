import CapReconstruction
/-! A typed seven-point projective plane witnesses failure without coprimality. -/
namespace BlockingFour.Fano
open Configuration ProjectivePlane Finset
private lemma possec {P L : Type*} [Membership P L] (S : Finset P) (l : L) (p : P) (ps:p∈S) (pl:p∈l) :
    1 ≤ sec S l := by
  classical
  exact Finset.card_pos.mpr ⟨p,mem_filter.mpr ⟨ps,pl⟩⟩
private lemma lesec {P L : Type*} [Membership P L] (S : Finset P) (l : L) : sec S l≤S.card := by
  classical
  exact Finset.card_le_card (Finset.filter_subset _ _)
def bits (p : Fin 7) : ℕ × ℕ × ℕ :=
  ((p.val+1)%2,((p.val+1)/2)%2,(p.val+1)/4)
def orth (p l : Fin 7) : Prop :=
  ((bits p).1*(bits l).1+(bits p).2.1*(bits l).2.1+(bits p).2.2*(bits l).2.2)%2=0
local instance : Membership (Fin 7) (Fin 7) := ⟨fun l p => orth p l⟩
local instance memDec (p l : Fin 7) : Decidable (p∈l) := inferInstanceAs (Decidable (_=0))
private theorem meet : ∀ x y : Fin 7, x≠y → ∃ z : Fin 7, z∈x ∧ z∈y := by decide
private theorem join : ∀ x y : Fin 7, x≠y → ∃ z : Fin 7, x∈z ∧ y∈z := by decide
set_option maxRecDepth 100000 in
private noncomputable instance plane : ProjectivePlane (Fin 7) (Fin 7) where
  exists_point := by decide
  exists_line := by decide
  eq_or_eq := by decide
  mkPoint := fun {x y} h => Classical.choose (meet x y h)
  mkPoint_ax := fun {x y} h => Classical.choose_spec (meet x y h)
  mkLine := fun {x y} h => Classical.choose (join x y h)
  mkLine_ax := fun {x y} h => Classical.choose_spec (join x y h)
  exists_config := ⟨0,1,3,5,0,4,by decide⟩
private theorem ord : order (Fin 7) (Fin 7)=2 := by
  have h := card_points (Fin 7) (Fin 7)
  simp only [Fintype.card_fin] at h
  have lo:=one_lt_order (Fin 7) (Fin 7)
  nlinarith [Nat.mul_le_mul_left (order (Fin 7) (Fin 7)) lo.le]

def vertices : Finset (Fin 7) := {0,1,3}
def linePoints : Finset (Fin 7) := {0,1,2}
private theorem zeroFit (S : Finset (Fin 7)) (hk : S.card=3) :
    residueMoment S 2 (fun _ : Fin 7 => (0:ℤ)) := by
  simp only [residueMoment,ord,hk,Fintype.card_fin,pencilWeight,Finset.sum_const_zero,zero_mul]
  refine ⟨by decide,by decide,by decide,?_⟩
  intro p; split_ifs <;> decide

theorem noncoprime_counterexample :
    residueMoment vertices 2 (fun _ : Fin 7 => (0:ℤ)) ∧
    ¬ (∀ l : Fin 7, 1 ≤ sec vertices l ∧ sec vertices l≤3) ∧
    residueMoment linePoints 2 (fun _ : Fin 7 => (0:ℤ)) ∧
    (∀ l : Fin 7, 1 ≤ sec linePoints l ∧ sec linePoints l≤3) := by
  refine ⟨zeroFit _ (by decide),?_,zeroFit _ (by decide),?_⟩
  · intro h
    have b:sec vertices (6:Fin 7)=0 := by
      simp [sec,vertices,Finset.filter_insert,show (0:Fin 7)∉(6:Fin 7) by decide,
        show (1:Fin 7)∉(6:Fin 7) by decide,show (3:Fin 7)∉(6:Fin 7) by decide]
    have :=h 6; omega
  · intro l
    have all : ∀ l : Fin 7, ∃ p : Fin 7, p∈linePoints ∧ p∈l := by decide
    obtain ⟨p,hp,pl⟩:=all l
    have sz : linePoints.card=3 := by decide
    exact ⟨possec linePoints l p hp pl, (lesec linePoints l).trans sz.le⟩
end BlockingFour.Fano
