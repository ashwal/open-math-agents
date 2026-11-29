import OMAReductions.R_Erdos101_erdos_101_R4_H2_R1_H2_R1
import OMAReductions.R_Erdos101_erdos_101_R1_H1_R4
import OMAReductions.R_Erdos101_erdos_101_R5

/-! The corrected rainbow sparsity statement follows from the focal triangle hypothesis of #42097. -/

open EuclideanGeometry OMA.R_Erdos101_erdos_101_R5
open scoped Classical
namespace OMA.ThreeFocusComparison

theorem rainbow_of_three_web (h : OMA.R_Erdos101_erdos_101_R5.H2) :
    OMA.R_Erdos101_erdos_101_R4_H2_R1_H2_R1.H2 := by
  intro c δ hc hδ
  let η := min c δ / 3
  have hη : 0 < η := div_pos (lt_min hc hδ) (by norm_num)
  obtain ⟨N, sparsity⟩ := h η hη
  refine ⟨N, ?_⟩
  intro V Z X Y T hN nc hZ hX hY hT dZX dZY dZT dXY dXT dYT ho ha hb Q props inj W hW deg focal
  let a : ℝ² := EuclideanSpace.single 0 (1 : ℝ)
  let b : ℝ² := EuclideanSpace.single 1 (1 : ℝ)
  have hab : (0 : ℝ²) ≠ a := by
    intro he
    have := congrArg (fun p : ℝ² => p 0) he
    simp [a] at this
  have tri : ¬ Collinear ℝ ({0,a,b} : Set ℝ²) := by
    intro col
    have hbline : b ∈ line[ℝ,(0:ℝ²),a] :=
      col.mem_affineSpan_of_mem_of_ne (by simp) (by simp) (by simp) hab
    have := (OMA.R_Erdos101_erdos_101_R1_H1_R4.standard_frame_sides_iff b).1.mp hbline
    simp [b] at this
  obtain ⟨h0a,hab',hb0⟩ := focal_vertices_pairwise_ne tri
  have sides (w) (hw : w ∈ W) :
      w ∉ line[ℝ,(0:ℝ²),a] ∧ w ∉ line[ℝ,a,b] ∧ w ∉ line[ℝ,b,(0:ℝ²)] := by
    obtain ⟨hx,hy,hs,-⟩ := focal w hw
    obtain ⟨s1,s2,s3⟩ := OMA.R_Erdos101_erdos_101_R1_H1_R4.standard_frame_sides_iff w
    exact ⟨fun h => hy (s1.mp h),fun h => hs (s3.mp h),fun h => hx (s2.mp (by
      simpa [Set.pair_comm] using h))⟩
  have zne {z w : ℝ²} (hz : z ∈ Z) (hw : w ∈ Y) : z ≠ w :=
    fun he => Finset.disjoint_left.mp dZY hz (he ▸ hw)
  have qline {q} (hq : q ∈ Q) : line[ℝ,q.1,q.2.2.1] ∈ linesWithPointsFor 4 (V : Set ℝ²) := by
    obtain ⟨q0,-,q2,-,hline,hm,-⟩ := props q hq
    rwa [line_through hline (left_mem_affineSpan_pair ℝ _ _) hm (zne q0 q2)]
  have ray {w z : ℝ²} (conn : ∃ q ∈ Q, q.1 = z ∧ q.2.2.1 = w) :
      line[ℝ,z,w] ∈ linesWithPointsFor 4 (V : Set ℝ²) := by
    obtain ⟨q,hq,rfl,rfl⟩ := conn
    exact qline hq
  have rays (w) (hw : w ∈ W) :
      line[ℝ,(0:ℝ²),w] ∈ linesWithPointsFor 4 (V : Set ℝ²) ∧
      line[ℝ,a,w] ∈ linesWithPointsFor 4 (V : Set ℝ²) ∧
      line[ℝ,b,w] ∈ linesWithPointsFor 4 (V : Set ℝ²) := by
    obtain ⟨-,-,-,r,s,t⟩ := focal w hw
    exact ⟨ray r,ray s,ray t⟩
  by_contra! hlarge
  have hv : 0 ≤ (V.card : ℝ) := by positivity
  have hscale : η * (V.card : ℝ) * 3 ≤ c * V.card := by
    dsimp [η]
    linarith [mul_le_mul_of_nonneg_right (min_le_left c δ) hv]
  have dscale : η * (V.card : ℝ) * 3 ≤ δ * V.card := by
    dsimp [η]
    linarith [mul_le_mul_of_nonneg_right (min_le_right c δ) hv]
  have foc_bound (z : ℝ²) (hz : z ∈ Z)
      (sz : ∀ w ∈ W, line[ℝ,z,w] ∈ linesWithPointsFor 4 (V : Set ℝ²)) :
      η * (V.card : ℝ) ≤ (W.image (fun w => line[ℝ,z,w])).card := by
    have hsz := focal_pencil_size_bound (hW.trans hY) (hZ hz)
      (fun hw => zne hz (hW hw) rfl) sz
    have hsz' : (W.card : ℝ) ≤ 3 * (W.image (fun w => line[ℝ,z,w])).card := by exact_mod_cast hsz
    linarith
  have result := sparsity V W hN (hW.trans hY) nc 0 a b (hZ ho) (hZ ha) (hZ hb) tri
    (fun w hw => ⟨(sides w hw).1,(sides w hw).2.1,(sides w hw).2.2,rays w hw⟩)
    (focal_pencils_disjoint h0a (fun w hw => (sides w hw).1))
    (focal_pencils_disjoint hab' (fun w hw => (sides w hw).2.1))
    (focal_pencils_disjoint hb0 (fun w hw => (sides w hw).2.2))
    (foc_bound 0 ho (fun w hw => (rays w hw).1))
    (foc_bound a ha (fun w hw => (rays w hw).2.1))
    (foc_bound b hb (fun w hw => (rays w hw).2.2))
  have hsmall := result (by
    intro w hw
    let F := Q.filter (fun q => q.2.2.1 = w)
    let D := F.image Prod.fst
    have hdZ : D ⊆ Z := by
      intro z hz
      obtain ⟨q,hq,rfl⟩ := Finset.mem_image.mp hz
      exact (props q (Finset.mem_filter.mp hq).1).1
    have hi : Set.InjOn Prod.fst (F : Set (ℝ² × ℝ² × ℝ² × ℝ²)) := by
      intro q hq r hr he
      obtain ⟨hq,eq⟩ := Finset.mem_filter.mp hq
      obtain ⟨hr,er⟩ := Finset.mem_filter.mp hr
      exact inj q hq r hr (Or.inr (Or.inl ⟨he,eq.trans er.symm⟩))
    have dsize : D.card = F.card := Finset.card_image_of_injOn hi
    have good (z) (hz : z ∈ D) : line[ℝ,w,z] ∈ linesWithPointsFor 4 (V : Set ℝ²) := by
      obtain ⟨q,hq,rfl⟩ := Finset.mem_image.mp hz
      have he : q.2.2.1 = w := (Finset.mem_filter.mp hq).2
      have hqQ : q ∈ Q := (Finset.mem_filter.mp hq).1
      simpa [he, Set.pair_comm] using qline hqQ
    let P := D.image (fun z => line[ℝ,w,z])
    have ct := focal_pencil_size_bound (hdZ.trans hZ) (hY (hW hw))
      (fun hd => zne (hdZ hd) (hW hw) rfl) good
    have ct' : (D.card : ℝ) ≤ 3 * (P.card : ℝ) := by exact_mod_cast ct
    have hwdeg : δ * (V.card : ℝ) ≤ F.card := deg w hw
    refine ⟨P, ?_, ?_⟩
    · rw [dsize] at ct'
      linarith
    · intro L hL
      obtain ⟨z,hz,rfl⟩ := Finset.mem_image.mp hL
      exact ⟨left_mem_affineSpan_pair ℝ _ _,good z hz⟩)
  linarith [mul_nonneg hη.le hv]
end OMA.ThreeFocusComparison

#print axioms OMA.ThreeFocusComparison.rainbow_of_three_web
