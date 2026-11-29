import OMAReductions.R_Erdos101_erdos_101_R4_H2_R1_H2_R1

/-! A dense set of linear-degree rainbow fibers supplies quadratically many
distinct four-point lines, so the exact Erdős 101 statement implies patched H2. -/
namespace OMA.HigherFocus
open EuclideanGeometry Finset Filter Asymptotics
open scoped Classical
open OMA.R_Erdos101_erdos_101_R4 (four_lines_finite four_points)

private theorem config_le_max (V : Finset ℝ²) (nc : NonCollinearFor 5 (V : Set ℝ²)) :
    (linesWithPointsFor 4 (V : Set ℝ²)).ncard ≤ Erdos101.numLinesWithFourPointMax V.card := by
  unfold Erdos101.numLinesWithFourPointMax
  apply le_csSup
  · refine ⟨V.card^2,?_⟩
    rintro m ⟨S,sz,fin,_,rfl⟩
    have sub : linesWithPointsFor 4 S ⊆ (S ×ˢ S).image (fun pq => line[ℝ,pq.1,pq.2]) := by
      rintro L ⟨⟨x,hx,y,hy,hxy,eq⟩,_⟩
      exact ⟨(x,y),⟨hx,hy⟩,eq⟩
    calc
      _ ≤ ((S ×ˢ S).image (fun pq => line[ℝ,pq.1,pq.2])).ncard :=
        Set.ncard_le_ncard sub ((fin.prod fin).image _)
      _ ≤ (S ×ˢ S).ncard := Set.ncard_image_le (fin.prod fin)
      _ = V.card ^ 2 := by rw [Set.ncard_prod,sz,pow_two]
  · exact ⟨(V : Set ℝ²),Set.ncard_coe_finset _,V.finite_toSet,nc,rfl⟩

abbrev Rainbow4 := ℝ² × ℝ² × ℝ² × ℝ²
private noncomputable def lineOfQ (q : Rainbow4) := line[ℝ,q.1,q.2.1]

/-- A rainbow four-point quadruple is uniquely determined by its supporting
line, since that line contains exactly one point from each disjoint class. -/
theorem rainbow_card_le_lines (V A B C D : Finset ℝ²) (Q : Finset Rainbow4)
    (aV : A ⊆ V) (bV : B ⊆ V) (cV : C ⊆ V) (dV : D ⊆ V)
    (ab : Disjoint A B) (ac : Disjoint A C) (ad : Disjoint A D)
    (bc : Disjoint B C) (bd : Disjoint B D) (cd : Disjoint C D)
    (inc : ∀ q ∈ Q, q.1 ∈ A ∧ q.2.1 ∈ B ∧ q.2.2.1 ∈ C ∧ q.2.2.2 ∈ D ∧
      lineOfQ q ∈ linesWithPointsFor 4 (V : Set ℝ²) ∧
      q.2.2.1 ∈ lineOfQ q ∧ q.2.2.2 ∈ lineOfQ q)
    (pair : ∀ q ∈ Q, ∀ r ∈ Q, q.1 = r.1 → q.2.1 = r.2.1 → q = r) :
    Q.card ≤ (linesWithPointsFor 4 (V : Set ℝ²)).ncard := by
  have sep {X Y : Finset ℝ²} (d : Disjoint X Y) {x y : ℝ²} (hx : x ∈ X) (hy : y ∈ Y) :
      x ≠ y := fun he => disjoint_left.mp d hx (he ▸ hy)
  have inj : Set.InjOn lineOfQ (Q : Set Rainbow4) := by
    intro q hq r hr eq
    obtain ⟨qa,qb,qc,qd,ql,qcl,qdl⟩ := inc q hq
    obtain ⟨ra,rb,_,_,_,_,_⟩ := inc r hr
    let P : Finset ℝ² := {q.1,q.2.1,q.2.2.1,q.2.2.2}
    have ps : P ⊆ V.filter (fun p => p ∈ lineOfQ q) := by
      intro p hp
      simp only [P,mem_insert,mem_singleton] at hp
      rcases hp with rfl|rfl|rfl|rfl
      · exact mem_filter.mpr ⟨aV qa,left_mem_affineSpan_pair _ _ _⟩
      · exact mem_filter.mpr ⟨bV qb,right_mem_affineSpan_pair _ _ _⟩
      · exact mem_filter.mpr ⟨cV qc,qcl⟩
      · exact mem_filter.mpr ⟨dV qd,qdl⟩
    have eqP : P = V.filter (fun p => p ∈ lineOfQ q) := by
      apply eq_of_subset_of_card_le ps
      rw [four_points ql]
      simp [P,sep ab qa qb,sep ac qa qc,sep ad qa qd,sep bc qb qc,sep bd qb qd,sep cd qc qd]
    have hr0 : r.1 ∈ P := by
      rw [eqP,eq]
      exact mem_filter.mpr ⟨aV ra,left_mem_affineSpan_pair _ _ _⟩
    have hr1 : r.2.1 ∈ P := by
      rw [eqP,eq]
      exact mem_filter.mpr ⟨bV rb,right_mem_affineSpan_pair _ _ _⟩
    apply pair q hq r hr
    · simpa [P,sep ab ra qb,sep ac ra qc,sep ad ra qd,eq_comm] using hr0
    · simpa [P,(sep ab qa rb).symm,sep bc rb qc,sep bd rb qd,eq_comm] using hr1
  rw [←card_image_of_injOn inj,←Set.ncard_coe_finset]
  apply Set.ncard_le_ncard _ (four_lines_finite V)
  intro L hL
  obtain ⟨q,hq,rfl⟩ := mem_image.mp hL
  exact (inc q hq).2.2.2.2.1

theorem erdos101_implies_patched_H2 (root : type_of% @Erdos101.erdos_101) :
    OMA.R_Erdos101_erdos_101_R4_H2_R1_H2_R1.H2 := by
  intro c δ hc hδ
  obtain ⟨N,hn⟩ := Filter.eventually_atTop.mp (root.bound (show 0 < c*δ/2 by positivity))
  refine ⟨max N 1,?_⟩
  intro V A B C D n nc aV bV cV dV ab ac ad bc bd cd _ _ _ Q inc pair W _ degree _
  have npos : (0:ℝ) < V.card := by
    exact_mod_cast (show 0 < V.card from (le_max_right _ _).trans n)
  have bound := hn V.card ((le_max_left _ _).trans n)
  change ‖(Erdos101.numLinesWithFourPointMax V.card : ℝ)‖ ≤ c*δ/2 * ‖(V.card:ℝ)^2‖ at bound
  rw [Real.norm_of_nonneg (Nat.cast_nonneg _),Real.norm_of_nonneg (sq_nonneg _)] at bound
  have qle := (rainbow_card_le_lines V A B C D Q aV bV cV dV ab ac ad bc bd cd inc
    (fun q hq r hr e0 e1 => pair q hq r hr (Or.inl ⟨e0,e1⟩))).trans (config_le_max V nc)
  have sum_le : (∑ w ∈ W, (Q.filter (fun q => q.2.2.1 = w)).card) ≤ Q.card := by
    classical
    have dc : (∑ w ∈ W, (Q.filter (fun q => q.2.2.1 = w)).card) =
        ∑ q ∈ Q, (W.filter (fun w => q.2.2.1 = w)).card :=
      sum_card_bipartiteAbove_eq_sum_card_bipartiteBelow (fun w (q : Rainbow4) => q.2.2.1 = w)
    rw [dc]
    calc
      _ ≤ ∑ q ∈ Q, 1 := sum_le_sum fun q _ => card_le_one.mpr (fun x hx y hy =>
        (mem_filter.mp hx).2.symm.trans (mem_filter.mp hy).2)
      _ = _ := by simp
  have real_sum : (W.card:ℝ)*(δ*(V.card:ℝ)) ≤ Q.card := by
    have lo := sum_le_sum degree
    rw [sum_const,nsmul_eq_mul] at lo
    exact lo.trans (by exact_mod_cast sum_le)
  have qr : (Q.card:ℝ) ≤ Erdos101.numLinesWithFourPointMax V.card := by exact_mod_cast qle
  by_contra! h
  have low := mul_le_mul_of_nonneg_right h (show 0 ≤ δ*(V.card:ℝ) by positivity)
  have total := ((low.trans real_sum).trans qr).trans bound
  nlinarith [mul_pos (mul_pos hc hδ) (sq_pos_of_pos npos)]

end OMA.HigherFocus
#print axioms OMA.HigherFocus.erdos101_implies_patched_H2
