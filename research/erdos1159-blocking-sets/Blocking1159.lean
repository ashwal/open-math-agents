import FormalConjectures.ErdosProblems.«1159»

/-!
Exact finite projective-to-affine completion criteria for Erdős 1159.

The private-tangent property of minimal blocking sets is classical; see
A. Blokhuis and A. E. Brouwer, “Blocking sets in Desarguesian projective
planes”, https://ir.cwi.nl/pub/1816/1816D.pdf . The classical private
tangent chart is complemented by an algorithm for a prescribed infinity line.
-/
namespace OMA.BlockingCharts
open Configuration Finset
open scoped Classical

variable {P L : Type*} [Membership P L] [Fintype P] [Fintype L]
noncomputable def points (h : L) : Finset P := univ.filter (fun x => x ∈ h)
noncomputable def trace (S : Finset P) (l : L) := S.filter (fun x => x ∈ l)
noncomputable abbrev load (S : Finset P) (l : L) := (trace S l).card
def Block (S : Finset P) (C : ℕ) := ∀ l : L, 1 ≤ load S l ∧ load S l ≤ C
def Affine (A : Finset P) (h : L) := ∀ x ∈ A, x ∉ h
noncomputable def forced (A : Finset P) (h : L) : Finset P :=
  (points h).filter (fun x => ∃ l : L, l ≠ h ∧ x ∈ l ∧ load A l = 0)
noncomputable def safe (A : Finset P) (h : L) (C : ℕ) : Finset P :=
  (points h).filter (fun x => ∀ l : L, l ≠ h → x ∈ l → load A l < C)

omit [Fintype L] in
@[simp] theorem mem_points {h : L} {p : P} : p ∈ points h ↔ p ∈ h := by simp [points]
omit [Fintype P] [Fintype L] in
@[simp] theorem mem_trace {S : Finset P} {l : L} {p : P} : p ∈ trace S l ↔ p ∈ S ∧ p ∈ l := mem_filter
@[simp] theorem mem_forced {A : Finset P} {h : L} {p : P} :
    p ∈ forced A h ↔ p ∈ h ∧ ∃ l : L, l ≠ h ∧ p ∈ l ∧ load A l = 0 := by simp [forced]
@[simp] theorem mem_safe {A : Finset P} {h : L} {C : ℕ} {p : P} :
    p ∈ safe A h C ↔ p ∈ h ∧ ∀ l : L, l ≠ h → p ∈ l → load A l < C := by simp [safe]

omit [Fintype P] [Fintype L] in
private theorem load_union_disjoint {A D : Finset P} (ad : Disjoint A D) (l : L) :
    load (A ∪ D) l = load A l + load D l := by
  unfold load trace
  rw [filter_union,card_union_of_disjoint (ad.mono (filter_subset _ _) (filter_subset _ _))]

private theorem affine_disjoint {A D : Finset P} {h : L} (ha : Affine A h) (hd : D ⊆ points h) :
    Disjoint A D := disjoint_left.mpr fun p hp hpd => ha p hp (mem_points.mp (hd hpd))

private theorem at_infinity {A D : Finset P} {h : L} (ha : Affine A h) (hd : D ⊆ points h) :
    trace (A ∪ D) h = D := by
  ext p
  simp only [mem_trace,mem_union]
  exact ⟨fun hp => hp.1.resolve_left (fun hpA => ha p hpA hp.2),
    fun hp => ⟨Or.inr hp,mem_points.mp (hd hp)⟩⟩

variable [ProjectivePlane P L]
private theorem direction_load {D : Finset P} {h l : L} (hd : D ⊆ points h) (ne : l ≠ h)
    {p : P} (pl : p ∈ l) (ph : p ∈ h) : load D l = if p ∈ D then 1 else 0 := by
  have only (x : P) (hx : x ∈ trace D l) : x = p :=
    (Nondegenerate.eq_or_eq (mem_trace.mp hx).2 pl (mem_points.mp (hd (mem_trace.mp hx).1)) ph).resolve_right ne
  split_ifs with hp
  · have : trace D l = {p} := by
      ext x
      exact ⟨fun h => mem_singleton.mpr (only x h),fun h => (mem_singleton.mp h) ▸ mem_trace.mpr ⟨hp,pl⟩⟩
    simp [load,this]
  · have : trace D l = ∅ := eq_empty_iff_forall_notMem.mpr fun x hx =>
      hp (only x hx ▸ (mem_trace.mp hx).1)
    simp [load,this]

/-- For a prescribed affine chart, all feasible completions form an interval
of direction subsets between those forced by holes and those allowed by cap. -/
theorem completion_iff {A D : Finset P} {h : L} (ha : Affine A h) (hd : D ⊆ points h) (C : ℕ) :
    Block (L:=L) (A ∪ D) C ↔
      (1 ≤ D.card ∧ D.card ≤ C) ∧
      (∀ l : L, l ≠ h → load A l ≤ C) ∧ forced A h ⊆ D ∧ D ⊆ safe A h C := by
  have add := load_union_disjoint (L:=L) (affine_disjoint ha hd)
  have atH : load (A ∪ D) h = D.card := congrArg card (at_infinity ha hd)
  constructor
  · intro hb
    refine ⟨atH ▸ hb h,fun l _ => ?_,?_,?_⟩
    · have upper := (hb l).2
      rw [add] at upper
      omega
    · intro x hx
      obtain ⟨xh,l,ne,xl,zero⟩ := mem_forced.mp hx
      have lower := (hb l).1
      rw [add,direction_load hd ne xl xh,zero] at lower
      split at lower <;> simp_all
    · intro x hx
      have xh := mem_points.mp (hd hx)
      refine mem_safe.mpr ⟨xh,fun l ne xl => ?_⟩
      have upper := (hb l).2
      rw [add,direction_load hd ne xl xh,if_pos hx] at upper
      omega
  · rintro ⟨size,cap,holes,ok⟩ l
    by_cases eq : l = h
    · subst l
      rwa [atH]
    obtain ⟨p,hp,_⟩ := HasPoints.existsUnique_point P L l h eq
    rw [add,direction_load hd eq hp.1 hp.2]
    by_cases hpd : p ∈ D
    · rw [if_pos hpd]
      have := (mem_safe.mp (ok hpd)).2 l eq hp.1
      omega
    · rw [if_neg hpd,add_zero]
      refine ⟨?_,cap l eq⟩
      by_contra! small
      exact hpd (holes (mem_forced.mpr ⟨hp.2,l,eq,hp.1,by omega⟩))

/-- The smallest completion uses exactly the forced directions if there are
any, or one safe direction otherwise. -/
theorem minimum_completion {A : Finset P} {h : L} (ha : Affine A h) {C : ℕ} (hc : 1 ≤ C) :
    (∃ D ⊆ points h, Block (L:=L) (A ∪ D) C ∧ D.card = max 1 (forced A h).card) ↔
      (∀ l : L, l ≠ h → load A l ≤ C) ∧ (forced A h).card ≤ C ∧
      forced A h ⊆ safe A h C ∧ (safe A h C).Nonempty := by
  constructor
  · rintro ⟨D,hd,hb,_⟩
    obtain ⟨⟨pos,upper⟩,cap,lo,hi⟩ := (completion_iff ha hd C).mp hb
    exact ⟨cap,(card_le_card lo).trans upper,lo.trans hi,(card_pos.mp pos).mono hi⟩
  · rintro ⟨cap,size,lo,⟨p,hp⟩⟩
    have hs : safe A h C ⊆ points h := fun x hx => mem_points.mpr (mem_safe.mp hx).1
    by_cases non : (forced A h).Nonempty
    · have lb := card_pos.mpr non
      refine ⟨forced A h,lo.trans hs,(completion_iff ha (lo.trans hs) C).mpr
        ⟨⟨lb,size⟩,cap,Subset.rfl,lo⟩,?_⟩
      exact (max_eq_right lb).symm
    · have empty := not_nonempty_iff_eq_empty.mp non
      have sub : {p} ⊆ safe A h C := singleton_subset_iff.mpr hp
      refine ⟨{p},sub.trans hs,(completion_iff ha (sub.trans hs) C).mpr
        ⟨by simpa using hc,cap,by simp [empty],sub⟩,by simp [empty]⟩

end OMA.BlockingCharts

/- The bounded blocking-set problem in a tangent chart or a prescribed chart. -/
namespace OMA.BlockingCharts
open Configuration Finset
open scoped Classical

variable {P L : Type*} [Membership P L] [Fintype P] [Fintype L] [ProjectivePlane P L]

def TangentChart (A : Finset P) (h : L) (p : P) (C : ℕ) : Prop :=
  p ∈ h ∧ Affine A h ∧ ∀ l : L, l ≠ h →
    (p ∈ l → load A l < C) ∧ (p ∉ l → 1 ≤ load A l ∧ load A l ≤ C)

theorem fixed_flag {A : Finset P} {h : L} {p : P} (hp : p ∈ h) (ha : Affine A h)
    {C : ℕ} (hc : 1 ≤ C) :
    TangentChart A h p C ↔ Block (L:=L) (insert p A) C := by
  have hd : {p} ⊆ points h := singleton_subset_iff.mpr (mem_points.mpr hp)
  have eq : A ∪ {p} = insert p A := by ext; simp 
  rw [←eq,completion_iff ha hd C]
  constructor
  · rintro ⟨_,_,loads⟩
    refine ⟨by simpa using hc,fun l hl => ?_,?_,?_⟩
    · by_cases pl : p ∈ l
      · exact ((loads l hl).1 pl).le
      · exact ((loads l hl).2 pl).2
    · intro x hx
      obtain ⟨xh,l,ne,xl,z⟩ := mem_forced.mp hx
      by_cases pl : p ∈ l
      · exact mem_singleton.mpr ((Nondegenerate.eq_or_eq xl pl xh hp).resolve_right ne)
      · have := ((loads l ne).2 pl).1
        omega
    · exact singleton_subset_iff.mpr (mem_safe.mpr ⟨hp,fun l ne pl => (loads l ne).1 pl⟩)
  · rintro ⟨_,cap,lo,hi⟩
    refine ⟨hp,ha,fun l ne => ⟨?_,?_⟩⟩
    · exact (mem_safe.mp (hi (mem_singleton_self p))).2 l ne
    · intro pl
      refine ⟨?_,cap l ne⟩
      by_contra! small
      obtain ⟨x,⟨xl,xh⟩,_⟩ := HasPoints.existsUnique_point P L l h ne
      have : x ∈ ({p}:Finset P) := lo (mem_forced.mpr ⟨xh,l,ne,xl,by omega⟩)
      exact pl (mem_singleton.mp this ▸ xl)

omit [ProjectivePlane P L] in
theorem private_core (S : Finset P) {C : ℕ} (hb : Block (L:=L) S C) :
    ∃ B ⊆ S, Block (L:=L) B C ∧ ∀ p ∈ B, ∃ h : L, trace B h = {p} := by
  let pool := S.powerset.filter (fun T => Block (L:=L) T C)
  have hs : S ∈ pool := mem_filter.mpr ⟨mem_powerset.mpr Subset.rfl,hb⟩
  obtain ⟨B,hm,mini⟩ := exists_min_image pool card ⟨S,hs⟩
  obtain ⟨hsB,hB⟩ := mem_filter.mp hm
  have bS := mem_powerset.mp hsB
  refine ⟨B,bS,hB,?_⟩
  intro p hp
  have notBlock : ¬ Block (L:=L) (B.erase p) C := by
    intro he
    have H := mini (B.erase p) (mem_filter.mpr ⟨mem_powerset.mpr ((erase_subset _ _).trans bS),he⟩)
    exact (not_le_of_gt (card_erase_lt_of_mem hp)) H
  obtain ⟨h,bad⟩ := not_forall.mp notBlock
  have sub : trace (B.erase p) h ⊆ trace B h :=
    fun x hx => mem_trace.mpr ⟨mem_of_mem_erase (mem_trace.mp hx).1,(mem_trace.mp hx).2⟩
  have upper := (card_le_card sub).trans (hB h).2
  have empty : trace (B.erase p) h = ∅ := card_eq_zero.mp (by
    by_contra! pos
    exact bad ⟨Nat.pos_of_ne_zero pos,upper⟩)
  have only (x : P) (hx : x ∈ trace B h) : x = p := by
    by_contra ne
    have : x ∈ trace (B.erase p) h := mem_trace.mpr ⟨mem_erase.mpr ⟨ne,(mem_trace.mp hx).1⟩,(mem_trace.mp hx).2⟩
    simp [empty] at this
  obtain ⟨x,hx⟩ := card_pos.mp (hB h).1
  have ep := only x hx
  refine ⟨h,?_⟩
  ext y
  exact ⟨fun hy => mem_singleton.mpr (only y hy),fun hy => (mem_singleton.mp hy) ▸ (ep ▸ hx)⟩

theorem erase_private {B : Finset P} {C : ℕ} (block : Block (L:=L) B C) {p : P} {h : L}
    (privateLine : trace B h = {p}) : TangentChart (B.erase p) h p C := by
  have member : p ∈ trace B h := privateLine ▸ mem_singleton_self _
  have mem := mem_trace.mp member
  have aff : Affine (B.erase p) h := by
    intro x hx xh
    have m : x ∈ trace B h := mem_trace.mpr ⟨mem_of_mem_erase hx,xh⟩
    exact (mem_erase.mp hx).1 (mem_singleton.mp (privateLine ▸ m))
  apply (fixed_flag mem.2 aff ((block h).1.trans (block h).2)).mpr
  simpa [insert_erase mem.1] using block

theorem plane_tangent_iff {C : ℕ} (hc : 1 ≤ C) :
    (∃ S : Finset P, Block (L:=L) S C) ↔ ∃ (h : L) (p : P) (A : Finset P), TangentChart A h p C := by
  constructor
  · rintro ⟨S,hS⟩
    obtain ⟨B,_,hb,pr⟩ := private_core S hS
    obtain ⟨_,_,_,l,_⟩ := @ProjectivePlane.exists_config P L _ _
    obtain ⟨p,hp⟩ := card_pos.mp (hb l).1
    obtain ⟨h,privateLine⟩ := pr p (mem_trace.mp hp).1
    exact ⟨h,p,B.erase p,erase_private hb privateLine⟩
  · rintro ⟨h,p,A,ht⟩
    exact ⟨insert p A,(fixed_flag ht.1 ht.2.1 hc).mp ht⟩

theorem chosen_chart_iff (h : L) {C : ℕ} (hc : 1 ≤ C) :
    (∃ S : Finset P, Block (L:=L) S C) ↔ ∃ A : Finset P, Affine A h ∧
      (∀ l : L, l ≠ h → load A l ≤ C) ∧ (forced A h).card ≤ C ∧
      forced A h ⊆ safe A h C ∧ (safe A h C).Nonempty := by
  constructor
  · rintro ⟨S,hS⟩
    let A := S.filter (fun p => p ∉ h)
    let D := trace S h
    have aff : Affine A h := fun _ hp => (mem_filter.mp hp).2
    have hd : D ⊆ points h := fun _ hp => mem_points.mpr (mem_trace.mp hp).2
    have decomp : A ∪ D = S := by ext x; simp [A,D,trace]; tauto
    obtain ⟨⟨pos,upper⟩,cap,lo,hi⟩ := (completion_iff aff hd C).mp (decomp ▸ hS)
    exact ⟨A,aff,cap,(card_le_card lo).trans upper,lo.trans hi,(card_pos.mp pos).mono hi⟩
  · rintro ⟨A,aff,cap,num,lo,non⟩
    obtain ⟨D,_,hb,_⟩ := (minimum_completion aff hc).mpr ⟨cap,num,lo,non⟩
    exact ⟨_,hb⟩

omit [ProjectivePlane P L] in
theorem root_set_iff (C : ℕ) :
    (∃ S : Set P, ∀ l : L, 1 ≤ (S ∩ {p : P | p ∈ l}).ncard ∧ (S ∩ {p : P | p ∈ l}).ncard ≤ C) ↔
    ∃ B : Finset P, Block (L:=L) B C := by
  have convert (B : Finset P) (l : L) : ((B : Set P) ∩ {p : P | p ∈ l}).ncard = load B l := by
    have he : ((trace B l : Finset P) : Set P) = (B : Set P) ∩ {p : P | p ∈ l} := by ext; simp
    rw [←he,Set.ncard_coe_finset]
  constructor
  · rintro ⟨S,hs⟩
    refine ⟨S.toFinset,fun l => ?_⟩
    simpa only [← convert,Set.coe_toFinset] using hs l
  · rintro ⟨B,hb⟩
    exact ⟨B,fun l => by simpa only [convert] using hb l⟩

theorem root_tangent_equivalence :
    (type_of% @Erdos1159.erdos_1159) ↔ ∃ C : ℕ, 1 < C ∧
      ∀ (P L : Type) [Membership P L] [Fintype P] [Fintype L] [ProjectivePlane P L],
        ∃ (h : L) (p : P) (A : Finset P), TangentChart A h p C := by
  constructor
  · rintro ⟨C,hc,H⟩
    exact ⟨C,hc,fun P L m f g j => (plane_tangent_iff hc.le).mp ((root_set_iff C).mp (H P L m f g j))⟩
  · rintro ⟨C,hc,H⟩
    exact ⟨C,hc,fun P L _ _ _ _ => (root_set_iff C).mpr ((plane_tangent_iff hc.le).mpr (H P L))⟩

end OMA.BlockingCharts
#print axioms OMA.BlockingCharts.root_tangent_equivalence
#print axioms OMA.BlockingCharts.chosen_chart_iff

/- Exact-size enumeration and reconstruction from a punctured blocking set. -/
namespace OMA.BlockingCharts
open Configuration Finset
open scoped Classical
variable {P L : Type*} [Membership P L] [Fintype P] [Fintype L] [ProjectivePlane P L]

/-- Count all size-k completions in a prescribed chart. -/
theorem completion_count {A : Finset P} {h : L} {C k : ℕ} (ha : Affine A h)
    (cap : ∀ l : L, l ≠ h → load A l ≤ C) (bounds : 1 ≤ k ∧ k ≤ C)
    (compatible : forced A h ⊆ safe A h C) (enough : (forced A h).card ≤ k) :
    (((points h).powersetCard k).filter (fun D => Block (L:=L) (A ∪ D) C)).card =
      ((safe A h C).card-(forced A h).card).choose (k-(forced A h).card) := by
  rw [←card_filter_powersetCard_subset _ _ _ compatible enough]
  congr 1
  ext D
  simp only [mem_filter,mem_powersetCard]
  constructor
  · rintro ⟨⟨sub,sz⟩,hb⟩
    obtain ⟨_,_,lo,hi⟩ := (completion_iff ha sub C).mp hb
    exact ⟨⟨hi,sz⟩,lo⟩
  · rintro ⟨⟨hi,sz⟩,lo⟩
    have sub : D ⊆ points h := fun p hp => mem_points.mpr (mem_safe.mp (hi hp)).1
    exact ⟨⟨sub,sz⟩,(completion_iff ha sub C).mpr ⟨sz ▸ bounds,cap,lo,hi⟩⟩

/-- A minimal blocking set can be reconstructed from the points off any
secant: its points on the secant are exactly the directions of missing lines. -/
theorem forced_reconstruction {A D : Finset P} {h : L} {C : ℕ}
    (ha : Affine A h) (hd : D ⊆ points h) (block : Block (L:=L) (A ∪ D) C)
    (privateTangents : ∀ p ∈ D, ∃ l : L, trace (A ∪ D) l = {p}) (secant : 2 ≤ D.card) :
    forced A h = D := by
  apply Subset.antisymm ((completion_iff ha hd C).mp block).2.2.1
  intro p hp
  obtain ⟨l,ht⟩ := privateTangents p hp
  have pon : p ∈ trace (A ∪ D) l := ht ▸ mem_singleton_self _
  have hInf : trace (A ∪ D) h = D := by
    ext x
    simp only [mem_trace,mem_union]
    exact ⟨fun v => v.1.resolve_left (fun va => ha x va v.2),fun xd => ⟨Or.inr xd,mem_points.mp (hd xd)⟩⟩
  have ne : l ≠ h := by
    rintro rfl
    rw [hInf] at ht
    simp [ht] at secant
  refine mem_forced.mpr ⟨mem_points.mp (hd hp),l,ne,(mem_trace.mp pon).2,?_⟩
  apply card_eq_zero.mpr
  apply eq_empty_iff_forall_notMem.mpr
  intro x hx
  have tx : x ∈ trace (A ∪ D) l := mem_trace.mpr ⟨mem_union_left _ (mem_trace.mp hx).1,(mem_trace.mp hx).2⟩
  have eq := mem_singleton.mp (ht ▸ tx)
  exact ha x (mem_trace.mp hx).1 (eq ▸ mem_points.mp (hd hp))

end OMA.BlockingCharts
#print axioms OMA.BlockingCharts.completion_count
#print axioms OMA.BlockingCharts.forced_reconstruction

namespace OMA.BlockingCharts
open Configuration Finset
open scoped Classical
variable {P L : Type*} [Membership P L] [Fintype P] [Fintype L] [ProjectivePlane P L]

omit [Fintype P] [Fintype L] in
theorem point_on_line (h : L) : ∃ p : P, p ∈ h := by
  obtain ⟨_,y,_,_,m,_,_,_,_,ym,_⟩ := @ProjectivePlane.exists_config P L _ _
  by_cases he : h = m
  · exact ⟨y,he ▸ ym⟩
  · exact ⟨HasPoints.mkPoint (P:=P) he,(HasPoints.mkPoint_ax (P:=P) he).1⟩

/-- One unit of slack makes every direction safe; only the number of directions
with missing lines needs to be controlled. -/
theorem slack_completion {A : Finset P} {h : L} {K r : ℕ} (ha : Affine A h)
    (cap : ∀ l : L, l ≠ h → load A l ≤ K) (holes : (forced A h).card ≤ r) :
    ∃ D ⊆ points h, Block (L:=L) (A ∪ D) (max (K+1) r) ∧ D.card = max 1 (forced A h).card := by
  have pos : 1 ≤ max (K+1) r := (by omega : 1 ≤ K+1).trans (le_max_left _ _)
  apply (minimum_completion ha pos).mpr
  have safeAll (p : P) (hp : p ∈ h) : p ∈ safe A h (max (K+1) r) :=
    mem_safe.mpr ⟨hp,fun l ne _ => (Nat.lt_succ_of_le (cap l ne)).trans_le (le_max_left _ _)⟩
  obtain ⟨p,hp⟩ := point_on_line (P:=P) h
  exact ⟨fun l ne => (cap l ne).trans ((Nat.le_succ _).trans (le_max_left _ _)),
    holes.trans (le_max_right _ _),fun _ hx => safeAll _ (mem_forced.mp hx).1,⟨p,safeAll p hp⟩⟩

theorem root_prescribed_relaxed :
    (type_of% @Erdos1159.erdos_1159) ↔ ∃ K : ℕ, 1 < K ∧
      ∀ (P L : Type) [Membership P L] [Fintype P] [Fintype L] [ProjectivePlane P L]
        (h : L), ∃ A : Finset P, Affine A h ∧ (∀ l : L, l ≠ h → load A l ≤ K) ∧
          (forced A h).card ≤ K := by
  constructor
  · rintro ⟨K,hk,H⟩
    refine ⟨K,hk,fun P L m f g j h => ?_⟩
    obtain ⟨A,ha,cap,holes,_,_⟩ := (chosen_chart_iff h hk.le).mp ((root_set_iff K).mp (H P L m f g j))
    exact ⟨A,ha,cap,holes⟩
  · rintro ⟨K,hk,H⟩
    refine ⟨K+1,by omega,fun P L m f g j => ?_⟩
    obtain ⟨_,_,_,h,_⟩ := @ProjectivePlane.exists_config P L m j
    obtain ⟨A,ha,cap,holes⟩ := @H P L m f g j h
    obtain ⟨D,_,hb,_⟩ := slack_completion ha cap holes
    apply (root_set_iff (K+1)).mpr
    exact ⟨A ∪ D,by simpa using hb⟩

end OMA.BlockingCharts
#print axioms OMA.BlockingCharts.root_prescribed_relaxed

/- The best projective cap for a prescribed affine trace is determined up to a single unit by two local statistics. -/
namespace OMA.BlockingCharts
open Configuration Finset
open scoped Classical
variable {P L : Type*} [Membership P L] [Fintype P] [Fintype L] [ProjectivePlane P L]

noncomputable def baseCap (A : Finset P) (h : L) : ℕ :=
  max 1 (max (forced A h).card ((univ.erase h).sup (load A)))

theorem cap_lower {A D : Finset P} {h : L} {C : ℕ} (ha : Affine A h) (hd : D ⊆ points h)
    (hb : Block (L:=L) (A ∪ D) C) : baseCap A h ≤ C := by
  obtain ⟨⟨pos,upper⟩,cap,lo,_⟩ := (completion_iff ha hd C).mp hb
  exact max_le (pos.trans upper) (max_le ((card_le_card lo).trans upper)
    (Finset.sup_le fun l hl => cap l (mem_erase.mp hl).1))

theorem optimal_cap {A : Finset P} {h : L} (ha : Affine A h) :
    let K := baseCap A h
    let T := safe A h K
    let opt := if forced A h ⊆ T ∧ T.Nonempty then K else K+1
    (∃ D ⊆ points h, Block (L:=L) (A ∪ D) opt) ∧
      ∀ D ⊆ points h, ∀ C, Block (L:=L) (A ∪ D) C → opt ≤ C := by
  dsimp only
  let K := baseCap A h
  have pos : 1 ≤ K := le_max_left _ _
  have num : (forced A h).card ≤ K := (le_max_left _ _).trans (le_max_right _ _)
  have cap (l : L) (ne : l ≠ h) : load A l ≤ K :=
    (Finset.le_sup (f:=load A) (mem_erase.mpr ⟨ne,mem_univ _⟩)).trans
      ((le_max_right _ _).trans (le_max_right _ _))
  split_ifs with ok
  · obtain ⟨D,sub,hb,_⟩ := (minimum_completion ha pos).mpr ⟨cap,num,ok.1,ok.2⟩
    exact ⟨⟨D,sub,hb⟩,fun _ sub _ block => cap_lower ha sub block⟩
  · obtain ⟨D,sub,hb,_⟩ := slack_completion ha cap num
    refine ⟨⟨D,sub,by simpa [K] using hb⟩,?_⟩
    intro D sub C block
    have ge := cap_lower ha sub block
    apply Nat.succ_le_of_lt
    apply lt_of_le_of_ne ge
    rintro rfl
    obtain ⟨⟨size,_⟩,_,lo,hi⟩ := (completion_iff ha sub _).mp block
    exact ok ⟨lo.trans hi,(card_pos.mp size).mono hi⟩

end OMA.BlockingCharts
#print axioms OMA.BlockingCharts.completion_iff
#print axioms OMA.BlockingCharts.minimum_completion
#print axioms OMA.BlockingCharts.slack_completion
#print axioms OMA.BlockingCharts.optimal_cap
