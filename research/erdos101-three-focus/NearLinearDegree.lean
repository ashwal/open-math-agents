import GrowingThreeFocus
import Official1641

/-!
# A near-linear degree lower bound at three prescribed foci

Genbox's formalization of the Solymosi–Stojaković global lower bound supplies the
four-point lines. The finite transfer keeps an explicit fraction of the degree
after coloring, pruning, adjoining the three foci, and affine normalization.
-/

section

/- The explicit finite-set input for Erdős 101 from Genbox's merged Erdős 588 proof #1641. -/
namespace OMA.SharpInput
open Real Filter EuclideanGeometry

theorem max_eq (n : ℕ) : Erdos588.numLinesWithPointsMax 4 n = Erdos101.numLinesWithFourPointMax n := rfl

private theorem realize (n : ℕ) (hp : 0 < Erdos101.numLinesWithFourPointMax n) :
    ∃ S : Finset ℝ², S.card = n ∧ NonCollinearFor 5 (S : Set ℝ²) ∧
       (linesWithPointsFor 4 (S : Set ℝ²)).ncard = Erdos101.numLinesWithFourPointMax n := by
  let counts : Set ℕ := {((linesWithPointsFor 4 S).ncard)| (S : Set ℝ²)
    (_ : S.ncard = n) (_ : S.Finite) (_ : NonCollinearFor 5 S)}
  have mem : sSup counts ∈ counts := by
    change 0 < sSup counts at hp
    by_contra hm
    have hu : sSup counts ≤ sSup counts - 1 := by
      apply csSup_le'
      intro a ha
      have hb : BddAbove counts := by
        by_contra h
        rw [csSup_of_not_bddAbove h] at hp
        simp at hp
      have le := le_csSup hb ha
      have ne : a ≠ sSup counts := fun e => hm (e ▸ ha)
      omega
    omega
  obtain ⟨S,hs,hfin,hcap,he⟩ := mem
  refine ⟨hfin.toFinset, ?_, ?_, ?_⟩
  · simpa [← Set.ncard_eq_toFinset_card S hfin] using hs
  · simpa only [hfin.coe_toFinset] using hcap
  · rw [hfin.coe_toFinset]
    change _ = sSup counts
    exact he

private theorem convert_power {x C : ℝ} (hx : 1 < x) :
    x ^ (2 - C / √(log x)) = x^2 * exp (-C * √(log x)) := by
  have hx0 : 0 < x := by linarith
  have hl := log_pos hx
  have hs := Real.sq_sqrt hl.le
  have hne := (sqrt_pos.2 hl).ne'
  rw [rpow_def_of_pos hx0]
  rw [show x^2 = exp (log x * 2) by rw [mul_two, Real.exp_add, Real.exp_log hx0,pow_two]]
  rw [← Real.exp_add]
  congr 1
  field_simp
  nlinarith [congrArg (fun t : ℝ => C*t) hs]

theorem four_line_witnesses : ∃ C : ℝ, 0 < C ∧ ∀ᶠ n : ℕ in atTop,
    ∃ S : Finset ℝ², S.card = n ∧ NonCollinearFor 5 (S : Set ℝ²) ∧
      (n:ℝ)^2 * Real.exp (-C * Real.sqrt (Real.log (n:ℝ))) ≤
        ((linesWithPointsFor 4 (S : Set ℝ²)).ncard : ℝ) := by
  obtain ⟨C,hC,bound⟩ := LayeredGrid.strong_lower 4 (by decide)
  refine ⟨C,hC,?_⟩
  filter_upwards [bound, eventually_ge_atTop 2] with n hn h2
  have hx : 1 < (n:ℝ) := by exact_mod_cast (by omega : 1 < n)
  rw [max_eq,convert_power hx] at hn
  have positive : 0 < (Erdos101.numLinesWithFourPointMax n : ℝ) := lt_of_lt_of_le (by positivity) hn
  obtain ⟨S,sz,nc,eq⟩ := realize n (by exact_mod_cast positive)
  exact ⟨S,sz,nc,eq ▸ hn⟩

end OMA.SharpInput

end

section

/- Quantitative planting from an individual planar four-line configuration,
with an explicit minimum degree and two upper bounds on its ambient size. -/
namespace FocusPlant
open ThreeFocus EuclideanGeometry
open scoped Classical

noncomputable def nfour (S : Finset Plane) := (linesWithPointsFor 4 (S : Set Plane)).ncard

theorem transfer_with_degree (S : Finset Plane) (d : ℕ) (hn : 4 ≤ S.card)
    (nc : NonCollinearFor 5 (S : Set Plane)) (rich : 64*S.card*d < nfour S) :
    ∃ C : Canonical, C.degree = d ∧ d ≤ C.V.card ∧ 4 ≤ C.V.card ∧
      C.V.card ≤ 7*S.card+3 ∧ C.V.card ≤ 10*C.V2.card+3 := by
  obtain ⟨U,Z,X,W,T,Q,sub,ud,hu,hw,D⟩ := OMA.RainbowCore.finite_core S d hn nc rich
  let A : Core := ⟨U,Z,X,W,T,Q,D.nc,D.sub0,D.sub1,D.sub2,D.sub3,
    D.d01,D.d02,D.d03,D.d12,D.d13,D.d23,D.rows,D.pairs⟩
  obtain ⟨P⟩ := augment A
  have deep (w : Plane) (hw : w ∈ P.R.V2) : d ≤ deg P.R.Q w :=
    (D.degree w (show w ∈ A.V2 from P.marked ▸ hw)).trans (P.degree w)
  obtain ⟨C,rv,rw',rd⟩ := canonicalize P.R P.f P.inj P.in0 P.noncol P.off P.common d deep
  have ws : C.V2.card = W.card := rw'.trans (congrArg Finset.card P.marked)
  have vs : C.V.card = U.card+3+6*W.card := rv.trans P.size
  have le := Finset.card_le_card D.sub2
  have us := Finset.card_le_card sub
  exact ⟨C,rd,by omega,by omega,by omega,by omega⟩

/-- A positive input line count yields a canonical geometry certifying the
integer minimum degree floor(t/(128n)).  A divergent t/n forces unbounded
ambient cardinality in the same output. -/
theorem quantitative_transfer (S : Finset Plane) (hn : 4 ≤ S.card)
    (nc : NonCollinearFor 5 (S : Set Plane)) (pos : 0 < nfour S) :
    ∃ C : Canonical, C.degree = nfour S / (128*S.card) ∧
      C.degree ≤ C.V.card ∧ 4 ≤ C.V.card ∧ C.V.card ≤ 7*S.card+3 ∧
      C.V.card ≤ 10*C.V2.card+3 ∧ nfour S < 128*S.card*(C.degree+1) := by
  let d := nfour S / (128*S.card)
  have ub := Nat.mul_div_le (nfour S) (128*S.card)
  have bound : 128*S.card*d ≤ nfour S := by
    unfold d; simpa [Nat.mul_comm] using ub
  have rich : 64*S.card*d < nfour S := by
    by_cases hz : d = 0
    · simpa [hz] using pos
    · have hp : 0 < S.card*d := Nat.mul_pos ((by omega) : 0 < S.card) (Nat.pos_of_ne_zero hz)
      rw [Nat.mul_assoc] at bound ⊢
      omega
  obtain ⟨C,eq,le,four,ubV,ubW⟩ := transfer_with_degree S d hn nc rich
  refine ⟨C,eq,eq.symm ▸ le,four,ubV,ubW,?_⟩
  rw [eq,Nat.mul_comm]
  exact (Nat.div_lt_iff_lt_mul (by omega : 0 < 128*S.card)).mp (Nat.lt_succ_self d)

theorem real_degree_bound {n t d : ℕ} (hn : 0 < n) (h : t < 128*n*(d+1))
    (rich : 256*n ≤ t) : (t:ℝ)/(256*n) ≤ d := by
  have hn' : 0 < (n:ℝ) := by exact_mod_cast hn
  have dd : 1 ≤ d := by
    by_contra! H
    have : d = 0 := by omega
    simp [this] at h
    omega
  have bound : t ≤ 256*n*d := by
    have mul := Nat.mul_le_mul_left (128*n) (show d+1 ≤ 2*d by omega)
    nlinarith
  apply (div_le_iff₀ (by positivity)).mpr
  exact_mod_cast (show t ≤ d*(256*n) by simpa [Nat.mul_comm] using bound)
end FocusPlant

end

section

/- Boundary cases and a total finite transfer for every five-free input. -/
namespace FocusPlant
open ThreeFocus EuclideanGeometry
open scoped Classical
open OMA.R_Erdos101_erdos_101_R4

lemma four_le_of_positive {S : Finset Plane} (h : 0 < nfour S) : 4 ≤ S.card := by
  classical
  let fin := four_lines_finite S
  have pos : 0 < fin.toFinset.card := by
    change 0 < (linesWithPointsFor 4 (S : Set Plane)).ncard at h
    rwa [Set.ncard_eq_toFinset_card _ fin] at h
  obtain ⟨L,hL⟩ := Finset.card_pos.mp pos
  rw [← four_points (fin.mem_toFinset.mp hL)]
  exact Finset.card_filter_le ..

lemma zero_certificate : ∃ C : Canonical, C.V.card ≤ 3 ∧ C.V2.card = 0 ∧ C.degree = 0 := by
  classical
  let V : Finset Plane := {0,EuclideanSpace.single 0 (1:ℝ),EuclideanSpace.single 1 (1:ℝ)}
  have size : V.card ≤ 3 := Finset.card_le_three
  have nc : NonCollinearFor 5 (V : Set Plane) := by
    intro A ha _ hcard _
    have le := Set.ncard_le_ncard ha V.finite_toSet
    rw [Set.ncard_coe_finset,hcard] at le
    omega
  let A : Core := ⟨V,V,∅,∅,∅,∅,nc,Finset.Subset.rfl,by simp,by simp,by simp,by simp,
    by simp,by simp,by simp,by simp,by simp,by simp,by simp⟩
  let C : Canonical := { toCore := A
                         origin := by change (0:Plane) ∈ V; simp [V]
                         xaxis := by change _ ∈ V; simp [V]
                         yaxis := by change _ ∈ V; simp [V]
                         common := by simp [A]
                         degree := 0
                         degree_le := by simp [A] }
  exact ⟨C,size,rfl,rfl⟩

/-- Complete finite result including sets with fewer than four points or no
four-point lines. A positive input line count produces nonempty marked neighbors. -/
theorem total_transfer (S : Finset Plane) (hc : NonCollinearFor 5 (S : Set Plane)) :
    ∃ C : Canonical, C.degree = nfour S / (128*S.card) ∧ C.degree ≤ C.V.card ∧
      C.V.card ≤ 7*S.card+3 ∧ C.V.card ≤ 10*C.V2.card+3 ∧
      (0 < nfour S → C.V2.Nonempty ∧ nfour S < 128*S.card*(C.degree+1)) := by
  classical
  by_cases h : 0 < nfour S
  · obtain ⟨C,d,dm,four,sm,frac,lt⟩ := quantitative_transfer S (four_le_of_positive h) hc h
    exact ⟨C,d,dm,sm,frac,fun _ => ⟨Finset.card_pos.mp (by omega),lt⟩⟩
  · obtain ⟨C,sm,w,d⟩ := zero_certificate
    have hz : nfour S = 0 := Nat.eq_zero_of_not_pos h
    exact ⟨C,by simp [hz,d],by simp [d],by omega,by omega,fun H => False.elim (h H)⟩
end FocusPlant

end

section

/- A fixed multiplicative loss in the size of the configuration preserves
the exponent coefficient in the stretched-exponential lower rate. -/
namespace FocusRate
open Filter Real
noncomputable def rate (C x : ℝ) := x * exp (-C * sqrt (log x))

theorem as_exp {C x : ℝ} (hx : 0 < x) :
    rate C x = exp (log x - C*sqrt (log x)) := by
  rw [sub_eq_add_neg,exp_add,exp_log hx]
  simp [rate]

theorem rate_mono {C x y : ℝ} (hx : 1 ≤ x) (hxy : x ≤ y)
    (threshold : C ≤ 2*sqrt (log x)) : rate C x ≤ rate C y := by
  have xp := lt_of_lt_of_le zero_lt_one hx
  have xy := Real.sqrt_le_sqrt (Real.log_le_log xp hxy)
  have nx := Real.sq_sqrt (Real.log_nonneg hx)
  have ny := Real.sq_sqrt (Real.log_nonneg (hx.trans hxy))
  rw [as_exp xp,as_exp (xp.trans_le hxy),Real.exp_le_exp]
  nlinarith [mul_nonneg (sub_nonneg.mpr xy)
    (show 0 ≤ sqrt (log x) + sqrt (log y) - C by linarith)]

theorem plant_loss {C n M : ℝ} (hC : 0 ≤ C) (hn : 1 ≤ n)
    (hM : 1 ≤ M) (M8 : M ≤ 8*n) (threshold : C ≤ 2*sqrt (log M)) :
    rate C M ≤ 8*rate C n := by
  rcases le_total M n with le | le
  · have h := rate_mono hM le threshold
    have pos : 0 ≤ rate C n := mul_nonneg (by linarith) (exp_nonneg _)
    linarith
  · have hs := Real.sqrt_le_sqrt (Real.log_le_log (by linarith) le)
    have he := Real.exp_le_exp.mpr (mul_le_mul_of_nonpos_left hs (neg_nonpos.mpr hC))
    unfold rate
    calc
      _ ≤ (8*n)*exp (-C*sqrt (log n)) := mul_le_mul M8 he (exp_nonneg _) (by linarith)
      _ = _ := by ring

theorem sqrt_log_large : Tendsto (fun x : ℝ => sqrt (log x)) atTop atTop :=
  Real.tendsto_sqrt_atTop.comp Real.tendsto_log_atTop

theorem rate_large (C : ℝ) : Tendsto (rate C) atTop atTop := by
  have base := Real.tendsto_exp_atTop.comp sqrt_log_large
  apply tendsto_atTop_mono' atTop _ base
  filter_upwards [eventually_ge_atTop (1:ℝ),sqrt_log_large.eventually_ge_atTop (C+1)] with x hx ht
  change exp (sqrt (log x)) ≤ rate C x
  rw [as_exp (by linarith),Real.exp_le_exp]
  have sq := Real.sq_sqrt (Real.log_nonneg hx)
  nlinarith [mul_nonneg (Real.sqrt_nonneg (log x)) (show 0 ≤ sqrt (log x)-C-1 by linarith)]

/-- Any positive increment in the coefficient absorbs the fixed prefactor. -/
theorem absorb_prefactor (C ε K : ℝ) (he : 0 < ε) (hK : 0 < K) :
    ∀ᶠ x : ℝ in atTop, rate (C+ε) x ≤ rate C x / K := by
  filter_upwards [eventually_ge_atTop (1:ℝ),sqrt_log_large.eventually_ge_atTop (log K / ε)] with x hx ht
  have lt : log K ≤ ε*sqrt (log x) := (div_le_iff₀ he).mp ht |>.trans_eq (mul_comm _ _)
  rw [le_div_iff₀ hK,as_exp (by linarith),as_exp (by linarith),← exp_log hK,← exp_add,Real.exp_le_exp]
  linarith

end FocusRate

end

section

/- Transfer an existing global four-line lower rate to canonical examples.
The input and output configuration sizes need not be ordered. -/
namespace FocusRate
open Filter Real EuclideanGeometry FocusPlant
open scoped Classical

def GlobalInput (C : ℝ) : Prop := ∀ᶠ n : ℕ in atTop,
    ∃ S : Finset ℝ², S.card = n ∧ NonCollinearFor 5 (S : Set ℝ²) ∧
      (n:ℝ)^2 * exp (-C*sqrt (log n)) ≤ (nfour S : ℝ)

/-- The coefficient C in the exponential is unchanged at a fixed prefactor.
The stronger additive-rounding estimate is also retained. -/
theorem arbitrarily_large (C : ℝ) (hc : 0 ≤ C) (source : GlobalInput C) (L : ℕ) :
    ∃ R : Canonical, L ≤ R.V.card ∧ R.V.card ≤ 11*R.V2.card ∧
      R.V.card ≤ 10*R.V2.card+3 ∧ rate C R.V.card < 1024*((R.degree:ℝ)+1) ∧
      rate C R.V.card / 2048 ≤ R.degree := by
  obtain ⟨T,hT⟩ := eventually_atTop.mp (sqrt_log_large.eventually_ge_atTop C)
  obtain ⟨B,hB⟩ := exists_nat_gt (max T 33)
  let H := max B L
  have far : ∀ᶠ n : ℕ in atTop, 256*((H:ℝ)+1) ≤ rate C n :=
    ((rate_large C).comp tendsto_natCast_atTop_atTop).eventually_ge_atTop _
  obtain ⟨n,⟨S,sz,nc,hline⟩,n4,hn⟩ := (source.and ((eventually_ge_atTop 4).and far)).exists
  have np : 0 < (n:ℝ) := by exact_mod_cast (show 0<n by omega)
  have nline : (n:ℝ)*rate C n ≤ nfour S := by
    simpa [rate,pow_two,mul_assoc] using hline
  have qpos : 0 < nfour S := by
    have : (0:ℝ) < nfour S := lt_of_lt_of_le (mul_pos np (mul_pos np (exp_pos _))) nline
    exact_mod_cast this
  obtain ⟨R,_,dM,m4,ms,wc,rounding⟩ := quantitative_transfer S (by omega) nc qpos
  rw [sz] at ms rounding
  have upper : (nfour S:ℝ) < 128*(n:ℝ)*((R.degree:ℝ)+1) := by exact_mod_cast rounding
  have raw : rate C n < 128*((R.degree:ℝ)+1) := by
    apply (mul_lt_mul_iff_right₀ np).mp
    nlinarith only [nline.trans_lt upper]
  have dH : H ≤ R.degree := by
    have : (H:ℝ) ≤ R.degree := by nlinarith [show 0 ≤ (H:ℝ) by positivity]
    exact_mod_cast this
  have bigM : H ≤ R.V.card := dH.trans dM
  have mb : B ≤ R.V.card := (le_max_left _ L).trans bigM
  have mR : max T 33 ≤ (R.V.card:ℝ) := hB.le.trans (by exact_mod_cast mb)
  have htm := hT _ ((le_max_left _ _).trans mR)
  have n1 : 1 ≤ (n:ℝ) := by exact_mod_cast (show 1 ≤ n by omega)
  have m1 : 1 ≤ (R.V.card:ℝ) := by exact_mod_cast (show 1 ≤ R.V.card by omega)
  have cmp := plant_loss hc n1 m1 (by exact_mod_cast (show R.V.card ≤ 8*n by omega))
    (show C ≤ 2*sqrt (log R.V.card) by linarith)
  have approx : rate C R.V.card < 1024*((R.degree:ℝ)+1) := by linarith
  have m33 : 33 ≤ R.V.card := by exact_mod_cast (le_max_right T 33).trans mR
  have one : (1:ℝ) ≤ R.degree := by
    have : 1 ≤ B := by
      have : (33:ℝ) < B := (le_max_right _ _).trans_lt hB
      exact_mod_cast (show (1:ℝ) ≤ B by linarith)
    exact_mod_cast this.trans ((le_max_left B L).trans dH)
  refine ⟨R,(le_max_right _ _).trans bigM,by omega,wc,approx,?_⟩
  linarith

end FocusRate

end

section

/- The known global lower construction, transferred to one strictly
increasing sequence of canonical three-focus configurations. -/
namespace FocusRate
open Filter Real FocusPlant

def CanonicalRate (C : ℝ) : Prop := ∃ s : ℕ → Canonical,
    StrictMono (fun j => (s j).V.card) ∧
    (∀ j, (s j).V.card ≤ 11*(s j).V2.card) ∧
    (∀ c : ℝ, c < 1/10 → ∀ᶠ j in atTop, c*((s j).V.card:ℝ) ≤ (s j).V2.card) ∧
    (∀ j, rate C (s j).V.card < 1024*(((s j).degree:ℝ)+1)) ∧
    (∀ j, ∀ w ∈ (s j).V2, rate C (s j).V.card / 2048 ≤ deg (s j).Q w) ∧
    ∀ ε : ℝ, 0 < ε → ∀ᶠ j in atTop, ∀ w ∈ (s j).V2,
      rate (C+ε) (s j).V.card ≤ deg (s j).Q w

theorem sequence_from_input (C : ℝ) (hC : 0 ≤ C) (global : GlobalInput C) : CanonicalRate C := by
  choose pick info using arbitrarily_large C hC global
  let s : ℕ → Canonical := Nat.rec (pick 1) (fun _ prev => pick (prev.V.card+1))
  have mono : StrictMono (fun j => (s j).V.card) :=
    strictMono_nat_of_lt_succ (fun j => (info ((s j).V.card+1)).1)
  have each (j : ℕ) : (s j).V.card ≤ 11*(s j).V2.card ∧
        (s j).V.card ≤ 10*(s j).V2.card+3 ∧
        rate C (s j).V.card < 1024*(((s j).degree:ℝ)+1) ∧
        rate C (s j).V.card/2048 ≤ (s j).degree := by
    cases j with
    | zero => exact (info 1).2
    | succ j => exact (info ((s j).V.card+1)).2
  have toDegree (j : ℕ) (w) (hw : w ∈ (s j).V2) :
      rate C (s j).V.card/2048 ≤ deg (s j).Q w :=
    (each j).2.2.2.trans (by exact_mod_cast (s j).degree_le w hw)
  refine ⟨s,mono,fun j => (each j).1,?_,fun j => (each j).2.2.1,toDegree,?_⟩
  · intro c hc
    obtain ⟨N,bd⟩ := OMA.GrowthEndpoint.additive_density hc
    filter_upwards [mono.tendsto_atTop.eventually_ge_atTop N] with j hj
    exact bd _ _ hj (each j).2.1
  · intro ε hε
    have growth : Tendsto (fun j => ((s j).V.card:ℝ)) atTop atTop :=
      tendsto_natCast_atTop_atTop.comp mono.tendsto_atTop
    filter_upwards [growth.eventually (absorb_prefactor C ε 2048 hε (by norm_num))] with j hj
    exact fun w hw => hj.trans (toDegree j w hw)

theorem sharp_sequence : ∃ C : ℝ, 0 < C ∧ CanonicalRate C := by
  obtain ⟨C,hC,hsource⟩ := OMA.SharpInput.four_line_witnesses
  exact ⟨C,hC,sequence_from_input C hC.le hsource⟩

end FocusRate

end

section

/- Exact rainbow sparsity schema with an arbitrary degree scale g(n).
Any g eventually bounded above by a constant times the transferred rate fails. -/
namespace FocusRate
open Filter Real FocusPlant EuclideanGeometry
open scoped Classical

def DegreeSparsity (g : ℕ → ℝ) : Prop :=
  ∀ c' δ : ℝ, 0 < c' → 0 < δ → ∃ N : ℕ,
    ∀ V V0 V1 V2 V3 : Finset ℝ², N ≤ V.card → NonCollinearFor 5 (V : Set ℝ²) →
      V0 ⊆ V → V1 ⊆ V → V2 ⊆ V → V3 ⊆ V →
      Disjoint V0 V1 → Disjoint V0 V2 → Disjoint V0 V3 →
      Disjoint V1 V2 → Disjoint V1 V3 → Disjoint V2 V3 →
      (0 : ℝ²) ∈ V0 →
      (EuclideanSpace.single 0 (1 : ℝ) : ℝ²) ∈ V0 →
      (EuclideanSpace.single 1 (1 : ℝ) : ℝ²) ∈ V0 →
      ∀ Q : Finset (ℝ² × ℝ² × ℝ² × ℝ²),
        (∀ q ∈ Q, q.1 ∈ V0 ∧ q.2.1 ∈ V1 ∧ q.2.2.1 ∈ V2 ∧ q.2.2.2 ∈ V3 ∧
          line[ℝ, q.1, q.2.1] ∈ linesWithPointsFor 4 (V : Set ℝ²) ∧
          q.2.2.1 ∈ line[ℝ, q.1, q.2.1] ∧ q.2.2.2 ∈ line[ℝ, q.1, q.2.1]) →
        (∀ q ∈ Q, ∀ r ∈ Q, (q.1 = r.1 ∧ q.2.1 = r.2.1) ∨ (q.1 = r.1 ∧ q.2.2.1 = r.2.2.1) ∨
          (q.1 = r.1 ∧ q.2.2.2 = r.2.2.2) ∨ (q.2.1 = r.2.1 ∧ q.2.2.1 = r.2.2.1) ∨
          (q.2.1 = r.2.1 ∧ q.2.2.2 = r.2.2.2) ∨ (q.2.2.1 = r.2.2.1 ∧ q.2.2.2 = r.2.2.2) →
          q = r) →
        ∀ W2' : Finset ℝ², W2' ⊆ V2 →
          (∀ w ∈ W2', δ * g V.card ≤ (Q.filter (fun q => q.2.2.1 = w)).card) →
          (∀ w ∈ W2', w 0 ≠ 0 ∧ w 1 ≠ 0 ∧ w 0 + w 1 ≠ 1 ∧
            (∃ q ∈ Q, q.1 = (0 : ℝ²) ∧ q.2.2.1 = w) ∧
            (∃ q ∈ Q, q.1 = (EuclideanSpace.single 0 (1 : ℝ) : ℝ²) ∧ q.2.2.1 = w) ∧
            (∃ q ∈ Q, q.1 = (EuclideanSpace.single 1 (1 : ℝ) : ℝ²) ∧ q.2.2.1 = w)) →
          (W2'.card : ℝ) < c' * (V.card : ℝ)


theorem defeat_dominated_scales : ∃ C : ℝ, 0 < C ∧ ∀ g : ℕ → ℝ,
    (∃ K : ℝ, 0 < K ∧ ∀ᶠ n : ℕ in atTop, g n ≤ K*rate C n) → ¬ DegreeSparsity g := by
  obtain ⟨C,hC,s,mono,density,_,_,degree,_⟩ := sharp_sequence
  refine ⟨C,hC,?_⟩
  rintro g ⟨K,hK,dom⟩ claim
  obtain ⟨N,bound⟩ := claim (1/11) (1/(2048*K)) (by norm_num) (by positivity)
  obtain ⟨j,hN,hg⟩ := ((mono.tendsto_atTop.eventually_ge_atTop N).and (mono.tendsto_atTop.eventually dom)).exists
  let R := s j
  have abundant : (1/11:ℝ)*(R.V.card:ℝ) ≤ R.V2.card := by
    have h : (R.V.card:ℝ) ≤ 11*(R.V2.card:ℝ) := by exact_mod_cast density j
    linarith
  have minDegree (w) (hw : w ∈ R.V2) :
      (1/(2048*K)) * g R.V.card ≤ (R.Q.filter (fun q => q.2.2.1 = w)).card := by
    calc
      _ ≤ (1/(2048*K))*(K*rate C R.V.card) := mul_le_mul_of_nonneg_left hg (by positivity)
      _ = rate C R.V.card/2048 := by field_simp
      _ ≤ _ := degree j w hw
  have contradiction := bound R.V R.V0 R.V1 R.V2 R.V3 hN R.fiveFree R.s0 R.s1 R.s2 R.s3
    R.d01 R.d02 R.d03 R.d12 R.d13 R.d23 R.origin R.xaxis R.yaxis R.Q R.rows R.pairInj
    R.V2 (fun _ h => h) minDegree R.common
  exact (not_lt_of_ge abundant) contradiction

end FocusRate

end

#print axioms FocusRate.sharp_sequence
#print axioms FocusRate.defeat_dominated_scales
