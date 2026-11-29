import OMAReductions.R_Erdos101_erdos_101_R1_H1_R7
import Mathlib.Analysis.Convex.SpecificFunctions.Deriv

/-!
# Refutation of the coefficient-triple origin-circle capture hypothesis

Four points on each of finitely many rays give the required raw triples by rescaling.
Positive perturbations preserve the strict secant inequalities for triples of distinct
rays. A translated unit inversion also supplies genuine-circle witnesses. The marked points on the monomial curve admit a uniform bound on roots of all
nonzero polynomials of the proposed degree.
-/

namespace OriginCircleCounterexample
open MvPolynomial OMA.R_Erdos101_erdos_101_R1_H1_R7
open scoped Classical
noncomputable section

def weight (k : ℕ) (v : Fin 2 →₀ ℕ) := k * (v 0 + v 1) + v 1

theorem sparse_bound (G : MvPolynomial (Fin 2) ℝ) (d k : ℕ) (hd : d < k)
    (hne : G ≠ 0) (hdeg : G.totalDegree ≤ d) (s : Finset ℝ) :
    (s.filter fun t => eval ![t^k,t^(k+1)] G = 0).card ≤ (k+1)*d := by
  classical
  let p : Polynomial ℝ := ∑ v ∈ G.support, Polynomial.monomial (weight k v) (coeff v G)
  have bound (v) (hv : v ∈ G.support) : v 0 + v 1 ≤ d :=
    (support_sum_le_totalDegree hv).trans hdeg
  have hinj : Set.InjOn (weight k) (G.support : Set _) := by
    intro v hv w hw h
    have bv := bound v hv
    have bw := bound w hw
    have hmod := congrArg (· % k) h
    simp [weight, Nat.add_mod, Nat.mod_eq_of_lt (show v 1 < k by omega),
      Nat.mod_eq_of_lt (show w 1 < k by omega)] at hmod
    have hs : v 0 + v 1 = w 0 + w 1 := by
      change k * (v 0 + v 1) + v 1 = k * (w 0 + w 1) + w 1 at h
      have hm : k * (v 0 + v 1) = k * (w 0 + w 1) := by omega
      exact Nat.eq_of_mul_eq_mul_left (show 0 < k by omega) hm
    ext i; fin_cases i <;> simp_all
  have pne : p ≠ 0 := by
    obtain ⟨v,hv⟩ := support_nonempty.mpr hne
    have hh : p.coeff (weight k v) = coeff v G := by
      simp only [p, Polynomial.finsetSum_coeff, Polynomial.coeff_monomial]
      rw [Finset.sum_eq_single v]
      · simp
      · intro w hw hwv
        exact if_neg (fun h => hwv (hinj hw hv h))
      · simp [hv]
    intro hz
    exact (mem_support_iff.mp hv) (by simpa [hz] using hh.symm)
  have hpdeg : p.natDegree ≤ (k+1)*d := by
    apply Polynomial.natDegree_sum_le_of_forall_le
    intro v hv
    refine (Polynomial.natDegree_monomial_le _).trans ?_
    dsimp [weight]
    have b := bound v hv
    have h := Nat.mul_le_mul_left k b
    rw [Nat.add_mul, Nat.one_mul]
    omega
  apply le_trans _ hpdeg
  apply Polynomial.card_le_degree_of_subset_roots
  intro t ht
  apply (Polynomial.mem_roots pne).2
  change p.eval t = 0
  have eqn : p.eval t = eval ![t^k,t^(k+1)] G := by
    conv_rhs => rw [G.as_sum]
    simp only [p, Polynomial.eval_finsetSum, map_sum]
    apply Finset.sum_congr rfl
    intro v hv
    rw [eval_monomial_fin2, Polynomial.eval_monomial]
    simp only [Matrix.cons_val_zero, Matrix.cons_val_one]
    simp only [weight, pow_add, pow_mul, mul_pow]
    ring
  exact eqn.trans (Finset.mem_filter.mp ht).2

end
end OriginCircleCounterexample

namespace OriginCircleCounterexample
open Filter Topology
open scoped Classical
noncomputable section

abbrev Ix (n : ℕ) := Fin n × Fin 4
def arg {n : ℕ} (p : Ix n) : ℝ := (p.1.val : ℝ) + 1
def rad {n : ℕ} (k : ℕ) (e : ℝ) (p : Ix n) := arg p ^ k + p.2.val * e
def ht {n : ℕ} (k : ℕ) (e : ℝ) (p : Ix n) := rad k e p * (1 + arg p ^ 2)

theorem separation (k n : ℕ) (hk : 2 ≤ k) :
    ∃ e : ℝ, 0 < e ∧ ∀ p q r : Ix n, arg p < arg q → arg q < arg r →
      (ht k e q - ht k e p) * (arg r - arg q) <
      (ht k e r - ht k e q) * (arg q - arg p) := by
  have hsc : StrictConvexOn ℝ (Set.Ici 0) (fun t : ℝ => t^k + t^(k+2)) :=
    (strictConvexOn_pow hk).add (strictConvexOn_pow (by omega))
  have base (p q r : Ix n) (hpq : arg p < arg q) (hqr : arg q < arg r) :
      (ht k 0 q - ht k 0 p) * (arg r - arg q) <
      (ht k 0 r - ht k 0 q) * (arg q - arg p) := by
    have hs := hsc.slope_strict_mono_adjacent (x := arg p) (y := arg q) (z := arg r)
      (by simp [arg]; positivity) (by simp [arg]; positivity) hpq hqr
    have h := (div_lt_div_iff₀ (sub_pos.mpr hpq) (sub_pos.mpr hqr)).mp hs
    simpa [ht, rad, pow_add, mul_add] using h
  have ev : ∀ᶠ e : ℝ in 𝓝 0, ∀ p q r : Ix n, arg p < arg q → arg q < arg r →
      (ht k e q - ht k e p) * (arg r - arg q) <
      (ht k e r - ht k e q) * (arg q - arg p) := by
    simp only [Filter.eventually_all]
    intro p q r
    by_cases hpq : arg p < arg q
    · by_cases hqr : arg q < arg r
      · simp only [hpq, hqr, true_implies]
        apply Filter.Tendsto.eventually_lt _ _ (base p q r hpq hqr)
        all_goals apply ContinuousAt.tendsto; unfold ht rad; fun_prop
      · simp [hqr]
    · simp [hpq]
  have ev' := ev.filter_mono (nhdsWithin_le_nhds : 𝓝[>] (0 : ℝ) ≤ 𝓝 0)
  have pos : ∀ᶠ x : ℝ in 𝓝[>] (0 : ℝ), 0 < x := self_mem_nhdsWithin
  exact (pos.and ev').exists

end
end OriginCircleCounterexample

namespace OriginCircleCounterexample
open EuclideanGeometry
open scoped Classical
noncomputable section

def point {n : ℕ} (k : ℕ) (e : ℝ) (p : Ix n) : ℝ² :=
  WithLp.toLp 2 ![rad k e p, arg p * rad k e p]
def circle (a b c : ℝ) (u : ℝ²) := a*(u 0^2+u 1^2) + b*u 0 + c*u 1 = 0

theorem rpos {n} (k : ℕ) {e : ℝ} (he : 0 < e) (p : Ix n) : 0 < rad k e p := by
  unfold rad arg; positivity

theorem arg_eq {n} {p q : Ix n} : arg p = arg q ↔ p.1 = q.1 := by
  simp [arg, Fin.ext_iff]

theorem point_inj {n k} {e : ℝ} (he : 0 < e) : Function.Injective (point (n:=n) k e) := by
  intro p q h
  have hx : rad k e p = rad k e q := congrArg (fun u : ℝ² => u 0) h
  have hy : arg p * rad k e p = arg q * rad k e q := congrArg (fun u : ℝ² => u 1) h
  rw [hx] at hy
  have ht := mul_right_cancel₀ (rpos k he q).ne' hy
  apply Prod.ext (arg_eq.mp ht)
  apply Fin.ext
  unfold rad at hx
  rw [ht] at hx
  exact_mod_cast (mul_right_cancel₀ he.ne' (add_left_cancel hx))

theorem circle_iff {n k} {e : ℝ} (he : 0 < e) (p : Ix n) (a b c : ℝ) :
    circle a b c (point k e p) ↔ a * ht k e p + b + c * arg p = 0 := by
  change a*(rad k e p^2+(arg p * rad k e p)^2) + b*rad k e p + c*(arg p*rad k e p) = 0 ↔ _
  rw [show a*(rad k e p^2+(arg p * rad k e p)^2) + b*rad k e p + c*(arg p*rad k e p) =
      (a * ht k e p + b + c * arg p) * rad k e p by unfold ht; ring]
  simp [ne_of_gt (rpos k he p)]

theorem fiber_card {n : ℕ} (i : Fin n) :
    ((Finset.univ : Finset (Ix n)).filter fun p => p.1 = i).card = 4 := by
  classical
  have h : ((Finset.univ : Finset (Ix n)).filter fun p => p.1 = i) =
      (Finset.univ : Finset (Fin 4)).image (fun j => (i,j)) := by
    ext ⟨x,y⟩
    simp [eq_comm]
  rw [h, Finset.card_image_of_injective _ (by intro x y h; exact (Prod.mk.inj h).2)]
  simp

theorem line_count {n k} {e : ℝ} (he : 0 < e) {a b c : ℝ} (hbc : b ≠ 0 ∨ c ≠ 0)
    (hsep : ∀ p q r : Ix n, arg p < arg q → arg q < arg r →
      (ht k e q - ht k e p) * (arg r - arg q) <
      (ht k e r - ht k e q) * (arg q - arg p)) :
    ((Finset.univ : Finset (Ix n)).filter fun p => circle a b c (point k e p)).card ≤ 4 := by
  classical
  let U := (Finset.univ : Finset (Ix n)).filter fun p => circle a b c (point k e p)
  change U.card ≤ 4
  have eqn (p) (hp : p ∈ U) := (circle_iff he p a b c).mp (Finset.mem_filter.mp hp).2
  by_cases ha : a = 0
  · by_cases h : U.Nonempty
    · obtain ⟨p,hp⟩ := h
      refine (Finset.card_le_card (show U ⊆ Finset.univ.filter (fun q : Ix n => q.1 = p.1) from ?_)).trans
        (fiber_card p.1).le
      intro q hq
      apply Finset.mem_filter.mpr
      refine ⟨Finset.mem_univ _, arg_eq.mp ?_⟩
      have ep := eqn p hp
      have eq := eqn q hq
      simp only [ha, zero_mul, zero_add] at ep eq
      have hc : c ≠ 0 := by intro hz; simp [hz] at ep; tauto
      exact mul_left_cancel₀ hc (by linarith : c * arg q = c * arg p)
    · simp [Finset.not_nonempty_iff_eq_empty.mp h]
  have distinct {p q : Ix n} (hp : p ∈ U) (hq : q ∈ U) (hn : p ≠ q) : arg p ≠ arg q := by
    intro harg
    have ep := eqn p hp
    have eq := eqn q hq
    rw [harg] at ep
    have hh := mul_left_cancel₀ ha (show a * ht k e p = a * ht k e q by linarith)
    unfold ht at hh
    rw [harg] at hh
    have hr := mul_right_cancel₀ (show 1 + arg q ^ 2 ≠ 0 by positivity) hh
    unfold rad at hr
    rw [harg] at hr
    apply hn
    apply Prod.ext (arg_eq.mp harg)
    apply Fin.ext
    exact_mod_cast (mul_right_cancel₀ he.ne' (add_left_cancel hr))
  have no3 (p q r : Ix n) (hp : p ∈ U) (hq : q ∈ U) (hr : r ∈ U)
      (hpq : arg p < arg q) (hqr : arg q < arg r) : False := by
    have hs := hsep p q r hpq hqr
    have ep := eqn p hp
    have eq := eqn q hq
    have er := eqn r hr
    have hz : a*((ht k e q - ht k e p) * (arg r - arg q) -
        (ht k e r - ht k e q) * (arg q - arg p)) = 0 := by
      linear_combination (arg q - arg r)*ep + (arg r - arg p)*eq + (arg p - arg q)*er
    exact (sub_ne_zero.mpr hs.ne) ((mul_eq_zero.mp hz).resolve_left ha)
  by_contra! h
  obtain ⟨p,q,r,hp,hq,hr,hpq,hpr,hqr⟩ := Finset.two_lt_card_iff.mp (show 2 < U.card by omega)
  have pq := distinct hp hq hpq
  have pr := distinct hp hr hpr
  have qr := distinct hq hr hqr
  grind

end
end OriginCircleCounterexample

namespace OriginCircleCounterexample
open MvPolynomial EuclideanGeometry
open scoped Classical
noncomputable section

theorem refute_H2 : ¬ OMA.R_Erdos101_erdos_101_R1_H1_R7.H2 := by
  classical
  intro claim
  obtain ⟨d,c,hc,N,cap⟩ := claim (1/4) (by norm_num)
  let k := d + 2
  obtain ⟨m,hm⟩ := exists_nat_gt (((k+1)*d : ℕ) / c : ℝ)
  let n := N + m + 1
  obtain ⟨e,he,hsep⟩ := separation k n (by dsimp [k]; omega)
  let Pt := point (n:=n) k e
  let S := (Finset.univ : Finset (Ix n)).image Pt
  let zeroIx (i : Fin n) : Ix n := (i,0)
  let T := (Finset.univ : Finset (Fin n)).image (fun i => Pt (zeroIx i))
  have hinj : Function.Injective Pt := point_inj he
  have hcard : S.card = n*4 := by simp [S, Finset.card_image_of_injective _ hinj, Ix]
  have hTcard : T.card = n := by
    have hz : Function.Injective zeroIx := fun _ _ h => congrArg Prod.fst h
    simpa [T,Function.comp_def] using Finset.card_image_of_injective Finset.univ (hinj.comp hz)
  have sub : T ⊆ S := by
    intro u hu
    obtain ⟨i,_,rfl⟩ := Finset.mem_image.mp hu
    exact Finset.mem_image_of_mem _ (Finset.mem_univ _)
  have filterCard (a b c0 : ℝ) :
      (S.filter (circle a b c0)).card =
      ((Finset.univ : Finset (Ix n)).filter fun p => circle a b c0 (Pt p)).card := by
    simp only [S, Finset.filter_image, Finset.card_image_of_injective _ hinj]
  have nz (u) (hu : u ∈ S) : u 0 ^ 2 + u 1 ^ 2 ≠ 0 := by
    obtain ⟨p,_,rfl⟩ := Finset.mem_image.mp hu
    have h : 0 < (Pt p) 0 := rpos k he p
    positivity
  have upper (a b c0 : ℝ) (hbc : b ≠ 0 ∨ c0 ≠ 0) :
      (S.filter (circle a b c0)).card ≤ 4 := by
    rw [filterCard]; exact line_count he hbc hsep
  have rich (u) (hu : u ∈ T) : ∃ C : Finset (ℝ × ℝ × ℝ),
      (1/4 : ℝ) * S.card ≤ C.card ∧ ∀ abc ∈ C,
      (abc.2.1 ≠ 0 ∨ abc.2.2 ≠ 0) ∧ circle abc.1 abc.2.1 abc.2.2 u ∧
      (S.filter (circle abc.1 abc.2.1 abc.2.2)).card = 4 := by
    obtain ⟨i,_,rfl⟩ := Finset.mem_image.mp hu
    let scale (j : Fin n) : ℝ := (j.val : ℝ) + 1
    let abc (j : Fin n) : ℝ × ℝ × ℝ := (0,-scale j * arg (zeroIx i),scale j)
    have hi : Function.Injective abc := by
      intro x y h
      have h' := congrArg (fun v : ℝ × ℝ × ℝ => v.2.2) h
      change scale x = scale y at h'
      simpa [scale, Fin.ext_iff] using h'
    refine ⟨Finset.univ.image abc, ?_, ?_⟩
    · rw [Finset.card_image_of_injective _ hi, hcard]
      simp; ring_nf; exact le_rfl
    · intro z hz
      obtain ⟨j,_,rfl⟩ := Finset.mem_image.mp hz
      have hj : scale j ≠ 0 := by dsimp [scale]; positivity
      have eqv (p : Ix n) : circle (abc j).1 (abc j).2.1 (abc j).2.2 (Pt p) ↔ p.1 = i := by
        rw [circle_iff he, ← arg_eq (p:=p) (q:=zeroIx i)]
        change 0 * _ + -scale j * arg (zeroIx i) + scale j * arg p = 0 ↔ _
        rw [show 0 * ht k e p + -scale j * arg (zeroIx i) + scale j * arg p =
          scale j * (arg p - arg (zeroIx i)) by ring]
        simp [hj,sub_eq_zero]
      refine ⟨Or.inr hj,(eqv _).2 rfl,?_⟩
      simpa only [filterCard, eqv] using fiber_card i
  obtain ⟨G,hG,hdeg,hcapture⟩ := cap S T (by rw [hcard]; dsimp [n]; omega) sub
    (by rw [hcard,hTcard]; push_cast; linarith) nz upper rich
  let s := (Finset.univ : Finset (Fin n)).image (fun i => arg (zeroIx i))
  let anchor (t : ℝ) : ℝ² := WithLp.toLp 2 ![t^k,t^(k+1)]
  have anchor_eq (i : Fin n) : Pt (zeroIx i) = anchor (arg (zeroIx i)) := by
    ext v
    fin_cases v
    · change rad k e (zeroIx i) = arg (zeroIx i) ^ k
      simp [rad,zeroIx]
    · change arg (zeroIx i) * rad k e (zeroIx i) = arg (zeroIx i) ^ (k+1)
      simp [rad,zeroIx,pow_succ,mul_comm]
  have Timage : T = s.image anchor := by
    simp only [T,s,Finset.image_image,Function.comp_def,anchor_eq]
  have limit := sparse_bound G d k (by dsimp [k]; omega) hG hdeg s
  have small : (T.filter fun u => eval (fun i => u i) G = 0).card ≤ (k+1)*d := by
    rw [Timage, Finset.filter_image]
    exact Finset.card_image_le.trans limit
  have hm' : (((k+1)*d : ℕ) : ℝ) < m*c := (div_lt_iff₀ hc).mp hm
  have hmn : (m : ℝ) ≤ (n*4 : ℕ) := by exact_mod_cast (show m ≤ n*4 by dsimp [n]; omega)
  have hstrict := hm'.trans_le (mul_le_mul_of_nonneg_right hmn hc.le)
  rw [hcard] at hcapture
  have hle : c * ((n*4 : ℕ) : ℝ) ≤ (((k+1)*d : ℕ) : ℝ) := hcapture.trans (by exact_mod_cast small)
  exact (not_lt_of_ge hle) (by simpa [mul_comm] using hstrict)
end
end OriginCircleCounterexample
namespace OMA.GenuineCircleTransfer
open EuclideanGeometry MvPolynomial
open scoped Classical Finset

noncomputable def e : ℝ² := !₂[1,0]
noncomputable def D (p : ℝ²) : ℝ := (p 0+1)^2 + p 1^2
noncomputable def Q (p : ℝ²) : ℝ := p 0^2 + p 1^2
noncomputable def F (p : ℝ²) : ℝ² := !₂[(p 0+1)/D p-1,p 1/D p]
noncomputable def E (a b c : ℝ) (p : ℝ²) : ℝ := a*Q p+b*p 0+c*p 1

theorem denominator_zero (p : ℝ²) : D p = 0 ↔ p = -e := by
  constructor
  · intro h
    unfold D at h
    ext i
    fin_cases i
    · change p 0 = -(1:ℝ)
      nlinarith [sq_nonneg (p 1)]
    · change p 1 = -(0:ℝ)
      nlinarith [sq_nonneg (p 0+1)]
  · rintro rfl
    norm_num [D,e]

theorem transformed_denominator (p : ℝ²) (hp : D p ≠ 0) : D (F p) = 1 / D p := by
  change ((p 0+1)/D p-1+1)^2 + (p 1/D p)^2 = 1/D p
  field_simp [hp]
  unfold D
  ring

theorem involutive_at (p : ℝ²) (hp : D p ≠ 0) : F (F p) = p := by
  ext i
  fin_cases i
  · change ((p 0+1)/D p-1+1)/D (F p)-1=p 0
    rw [transformed_denominator p hp]
    field_simp
    ring
  · change p 1/D p/D (F p)=p 1
    rw [transformed_denominator p hp]
    field_simp

theorem fixed_origin : F 0 = 0 := by
  ext i
  fin_cases i <;> norm_num [F,D]

theorem incidence (a b c : ℝ) (p : ℝ²) (hp : D p ≠ 0) :
    E a b c (F p) = E (a-b) (-b) c p / D p := by
  change a*(((p 0+1)/D p-1)^2+(p 1/D p)^2)+b*((p 0+1)/D p-1)+c*(p 1/D p) =
    ((a-b)*(p 0^2+p 1^2)+-b*p 0+c*p 1)/D p
  field_simp [hp]
  unfold D
  ring

/-- A nonvertical-normal radial line turns into a genuine quadratic circle. -/
theorem radial_to_genuine (b c : ℝ) (hb : b ≠ 0) :
    ∃ a' b' c' : ℝ, a' ≠ 0 ∧ b' ≠ 0 ∧
      ∀ p, D p ≠ 0 → (E a' b' c' (F p) = 0 ↔ b*p 0+c*p 1=0) := by
  refine ⟨-b,-b,c,neg_ne_zero.mpr hb,neg_ne_zero.mpr hb,?_⟩
  intro p hp
  rw [incidence _ _ _ _ hp]
  simp [E,hp]

/-- The exact cleared pullback has degree at most 2d and remains nonzero. -/
theorem polynomial_pullback (G : MvPolynomial (Fin 2) ℝ) (d : ℕ)
    (hG : G ≠ 0) (hd : G.totalDegree ≤ d) :
    ∃ H : MvPolynomial (Fin 2) ℝ, H ≠ 0 ∧ H.totalDegree ≤ 2*d ∧
      ∀ p, D p ≠ 0 → eval (fun i => p i) H = D p^d * eval (fun i => F p i) G := by
  obtain ⟨A,hA,da,hAe⟩ := OMA.R_Erdos101_erdos_101_R1_H1_R7.translate_pullback_poly G e d hG hd
  obtain ⟨B,hB,db,hBe⟩ := OMA.R_Erdos101_erdos_101_R1_H1_R7.inversion_pullback_poly A d hA da
  obtain ⟨H,hH,dh,hHe⟩ := OMA.R_Erdos101_erdos_101_R1_H1_R7.translate_pullback_poly B (-e) (2*d) hB db
  refine ⟨H,hH,dh,?_⟩
  intro p hp
  let z : ℝ² := p - (-e)
  have xz : z 0 = p 0 + 1 := by change p 0 - -1 = _; ring
  have yz : z 1 = p 1 := by change p 1 - -0 = _; ring
  have hz : z 0^2+z 1^2 = D p := by rw [xz,yz]; rfl
  rw [hHe]
  change eval (fun i => z i) B = _
  rw [hBe z (hz ▸ hp)]
  simp only [xz,yz,hAe]
  congr 3
  funext i
  fin_cases i <;> simp [F,e,D,PiLp.sub_apply]


theorem inj_on (S : Finset ℝ²) (off : ∀ p ∈ S, D p ≠ 0) :
    Set.InjOn F (S : Set ℝ²) := by
  intro p hp q hq h
  exact (involutive_at p (off p hp)).symm.trans ((congrArg F h).trans (involutive_at q (off q hq)))

theorem trace_card (S : Finset ℝ²) (off : ∀ p ∈ S, D p ≠ 0) (a b c : ℝ) :
    ((S.image F).filter (fun v => E a b c v = 0)).card =
      (S.filter (fun p => E (a-b) (-b) c p = 0)).card := by
  rw [Finset.filter_image, Finset.card_image_of_injOn ((inj_on S off).mono
    (Finset.coe_subset.mpr (Finset.filter_subset _ _)))]
  congr 1
  apply Finset.filter_congr
  intro p hp
  rw [incidence _ _ _ p (off p hp)]
  simp [off p hp]

theorem curve_trace (S : Finset ℝ²) (off : ∀ p ∈ S, D p ≠ 0)
    (G : MvPolynomial (Fin 2) ℝ) (d : ℕ) (hG : G ≠ 0) (hd : G.totalDegree ≤ d) :
    ∃ H : MvPolynomial (Fin 2) ℝ, H ≠ 0 ∧ H.totalDegree ≤ 2*d ∧
      ((S.image F).filter (fun v => eval (fun i => v i) G = 0)).card =
      (S.filter (fun p => eval (fun i => p i) H = 0)).card := by
  obtain ⟨H,hn,dh,ev⟩ := polynomial_pullback G d hG hd
  refine ⟨H,hn,dh,?_⟩
  rw [Finset.filter_image, Finset.card_image_of_injOn ((inj_on S off).mono
    (Finset.coe_subset.mpr (Finset.filter_subset _ _)))]
  congr 1
  apply Finset.filter_congr
  intro p hp
  rw [ev p (off p hp)]
  simp [off p hp]

theorem transfer (S : Finset ℝ²) (off : ∀ p ∈ S, D p ≠ 0) (nz : (0 : ℝ²) ∉ S)
    (cap : ∀ a b c : ℝ, b ≠ 0 ∨ c ≠ 0 → (S.filter (fun p => E a b c p = 0)).card ≤ 4)
    (quartets : ∀ p ∈ S, ∃ b c : ℝ, b ≠ 0 ∧ E 0 b c p = 0 ∧
      (S.filter (fun z => E 0 b c z = 0)).card = 4) :
    (S.image F).card = S.card ∧ (0 : ℝ²) ∉ S.image F ∧
    (∀ a b c : ℝ, b ≠ 0 ∨ c ≠ 0 →
      ((S.image F).filter (fun z => E a b c z = 0)).card ≤ 4) ∧
    (∀ v ∈ S.image F, ∃ a b c : ℝ, a ≠ 0 ∧ b ≠ 0 ∧ E a b c v = 0 ∧
      ((S.image F).filter (fun z => E a b c z = 0)).card = 4) := by
  refine ⟨Finset.card_image_of_injOn (inj_on S off), ?_, ?_, ?_⟩
  · intro h
    obtain ⟨p,hp,he⟩ := Finset.mem_image.mp h
    have eq := (involutive_at p (off p hp)).symm.trans ((congrArg F he).trans fixed_origin)
    exact nz (eq ▸ hp)
  · intro a b c hbc
    rw [trace_card S off]
    exact cap _ _ _ (by simpa using hbc)
  · intro v hv
    obtain ⟨p,hp,rfl⟩ := Finset.mem_image.mp hv
    obtain ⟨b,c,hb,hp0,hcard⟩ := quartets p hp
    refine ⟨-b,-b,c,neg_ne_zero.mpr hb,neg_ne_zero.mpr hb,?_,?_⟩
    · simp [incidence _ _ _ _ (off p hp),hp0]
    · simpa [trace_card S off] using hcard


/-- Arbitrarily many distinct raw labels, all encoding the same genuine circle. -/
theorem scale_genuine (S : Finset ℝ²) (v : ℝ²) (a b c : ℝ)
    (ha : a ≠ 0) (hb : b ≠ 0) (hv : E a b c v = 0)
    (hc : (S.filter (fun z => E a b c z = 0)).card = 4) (n : ℕ) :
    ∃ C : Finset (ℝ × ℝ × ℝ), C.card = n ∧
      ∀ k ∈ C, k.1 ≠ 0 ∧ k.2.1 ≠ 0 ∧ E k.1 k.2.1 k.2.2 v = 0 ∧
        (S.filter (fun z => E k.1 k.2.1 k.2.2 z = 0)).card = 4 := by
  let t (i : ℕ) : ℝ := i + 1
  let label (i : ℕ) : ℝ × ℝ × ℝ := (t i*a,t i*b,t i*c)
  have hn (i : ℕ) : t i ≠ 0 := by dsimp [t]; positivity
  have inj : Function.Injective label := by
    intro i j eq
    have hh := congrArg Prod.fst eq
    change t i * a = t j * a at hh
    have ht := mul_right_cancel₀ ha hh
    dsimp [t] at ht
    exact_mod_cast add_right_cancel ht
  have ev (i : ℕ) (z : ℝ²) : E (t i*a) (t i*b) (t i*c) z = t i*E a b c z := by
    unfold E
    ring
  refine ⟨(Finset.range n).image label, by rw [Finset.card_image_of_injective _ inj,Finset.card_range], ?_⟩
  intro k hk
  obtain ⟨i,_,rfl⟩ := Finset.mem_image.mp hk
  refine ⟨mul_ne_zero (hn i) ha,mul_ne_zero (hn i) hb,?_,?_⟩
  · change E (t i*a) (t i*b) (t i*c) v = 0
    rw [ev,hv,mul_zero]
  · change (S.filter (fun z => E (t i*a) (t i*b) (t i*c) z = 0)).card = 4
    simpa only [ev,mul_eq_zero,hn i,false_or] using hc



end OMA.GenuineCircleTransfer

namespace OriginCircleCounterexample
open MvPolynomial EuclideanGeometry OMA.GenuineCircleTransfer
open scoped Classical
noncomputable section

/-- The H2 statement with the additional nonzero quadratic-coefficient restriction. -/
def GenuineH2 : Prop :=
  ∀ τ : ℝ, 0 < τ → ∃ d : ℕ, ∃ c : ℝ, 0 < c ∧ ∃ N : ℕ,
    ∀ Sinv Tinv : Finset ℝ², N ≤ Sinv.card → Tinv ⊆ Sinv →
      τ * (Sinv.card : ℝ) ≤ Tinv.card →
      (∀ u ∈ Sinv, u 0 ^ 2 + u 1 ^ 2 ≠ 0) →
      (∀ a b c0 : ℝ, (b ≠ 0 ∨ c0 ≠ 0) →
        (Sinv.filter (fun u => a * (u 0 ^ 2 + u 1 ^ 2) + b * u 0 + c0 * u 1 = 0)).card ≤ 4) →
      (∀ u ∈ Tinv, ∃ C : Finset (ℝ × ℝ × ℝ), τ * (Sinv.card : ℝ) ≤ C.card ∧
        ∀ abc ∈ C, abc.1 ≠ 0 ∧ (abc.2.1 ≠ 0 ∨ abc.2.2 ≠ 0) ∧
          abc.1 * (u 0 ^ 2 + u 1 ^ 2) + abc.2.1 * u 0 + abc.2.2 * u 1 = 0 ∧
          (Sinv.filter (fun v => abc.1 * (v 0 ^ 2 + v 1 ^ 2) + abc.2.1 * v 0 + abc.2.2 * v 1 = 0)).card = 4) →
      ∃ G : MvPolynomial (Fin 2) ℝ, G ≠ 0 ∧ G.totalDegree ≤ d ∧
        c * (Sinv.card : ℝ) ≤ (Tinv.filter (fun u => eval (fun i => u i) G = 0)).card

theorem refute_genuine_H2 : ¬ GenuineH2 := by
  classical
  intro claim
  obtain ⟨d,c,hc,N,cap⟩ := claim (1/4) (by norm_num)
  let Dg := 2*d
  let k := Dg + 2
  obtain ⟨m,hm⟩ := exists_nat_gt (((k+1)*Dg : ℕ) / c : ℝ)
  let n := N + m + 1
  obtain ⟨e,he,hsep⟩ := separation k n (by dsimp [k]; omega)
  let Pt := point (n:=n) k e
  let S := (Finset.univ : Finset (Ix n)).image Pt
  let zeroIx (i : Fin n) : Ix n := (i,0)
  let T := (Finset.univ : Finset (Fin n)).image (fun i => Pt (zeroIx i))
  have hinj : Function.Injective Pt := point_inj he
  have hcard : S.card = n*4 := by simp [S, Finset.card_image_of_injective _ hinj, Ix]
  have hTcard : T.card = n := by
    have hz : Function.Injective zeroIx := fun _ _ h => congrArg Prod.fst h
    simpa [T,Function.comp_def] using Finset.card_image_of_injective Finset.univ (hinj.comp hz)
  have sub : T ⊆ S := by
    intro u hu
    obtain ⟨i,_,rfl⟩ := Finset.mem_image.mp hu
    exact Finset.mem_image_of_mem _ (Finset.mem_univ _)
  have filterCard (a b c0 : ℝ) :
      (S.filter (circle a b c0)).card =
      ((Finset.univ : Finset (Ix n)).filter fun p => circle a b c0 (Pt p)).card := by
    simp only [S, Finset.filter_image, Finset.card_image_of_injective _ hinj]
  have nz (u) (hu : u ∈ S) : u 0 ^ 2 + u 1 ^ 2 ≠ 0 := by
    obtain ⟨p,_,rfl⟩ := Finset.mem_image.mp hu
    have h : 0 < (Pt p) 0 := rpos k he p
    positivity
  have upper (a b c0 : ℝ) (hbc : b ≠ 0 ∨ c0 ≠ 0) :
      (S.filter (circle a b c0)).card ≤ 4 := by
    rw [filterCard]; exact line_count he hbc hsep
  have off (u) (hu : u ∈ S) : D u ≠ 0 := by
    obtain ⟨p,_,rfl⟩ := Finset.mem_image.mp hu
    have pos : 0 < (Pt p) 0 := rpos k he p
    unfold D
    positivity
  have zeroS : (0 : ℝ²) ∉ S := by
    intro hz
    simpa using nz 0 hz
  have quartets (u) (hu : u ∈ S) : ∃ b z : ℝ, b ≠ 0 ∧ E 0 b z u = 0 ∧
      (S.filter (fun v => E 0 b z v = 0)).card = 4 := by
    obtain ⟨p,_,rfl⟩ := Finset.mem_image.mp hu
    have eqv (q : Ix n) : circle 0 (-arg p) 1 (Pt q) ↔ q.1 = p.1 := by
      rw [circle_iff he, ← arg_eq (p:=q) (q:=p)]
      simp only [zero_mul,zero_add,one_mul]
      constructor <;> intro h <;> linarith
    refine ⟨-arg p,1,?_,(eqv p).2 rfl,?_⟩
    · have pos : 0 < arg p := by unfold arg; positivity
      exact neg_ne_zero.mpr pos.ne'
    · change (S.filter (circle 0 (-arg p) 1)).card = 4
      simpa only [filterCard,eqv] using fiber_card p.1
  obtain ⟨sc,zs,upp,wi⟩ := transfer S off zeroS upper quartets
  have sub' := Finset.image_subset_image (f:=F) sub
  have offT (p) (hp : p ∈ T) := off p (sub hp)
  have tc : (T.image F).card = T.card := Finset.card_image_of_injOn (inj_on T offT)
  have nz' (u) (hu : u ∈ S.image F) : u 0^2 + u 1^2 ≠ 0 := by
    intro hz
    have ux : u 0 = 0 := by nlinarith [sq_nonneg (u 1)]
    have uy : u 1 = 0 := by nlinarith [sq_nonneg (u 0)]
    have uz : u = 0 := by ext i; fin_cases i <;> assumption
    exact zs (uz ▸ hu)
  have rich (u) (hu : u ∈ T.image F) : ∃ C : Finset (ℝ × ℝ × ℝ),
      (1/4 : ℝ) * (S.image F).card ≤ C.card ∧ ∀ abc ∈ C, abc.1 ≠ 0 ∧
      (abc.2.1 ≠ 0 ∨ abc.2.2 ≠ 0) ∧ circle abc.1 abc.2.1 abc.2.2 u ∧
      ((S.image F).filter (circle abc.1 abc.2.1 abc.2.2)).card = 4 := by
    obtain ⟨a,b,c0,ha,hb,ev,cc⟩ := wi u (sub' hu)
    obtain ⟨C,cardC,good⟩ := scale_genuine _ _ _ _ _ ha hb ev cc n
    refine ⟨C,?_,?_⟩
    · rw [cardC,sc,hcard]; push_cast; linarith
    · intro abc hh
      obtain ⟨ha',hb',ev',cc'⟩ := good abc hh
      exact ⟨ha', Or.inl hb', ev', cc'⟩
  obtain ⟨G',hG',hd',hc'⟩ := cap (S.image F) (T.image F)
    (by rw [sc,hcard]; dsimp [n]; omega) sub'
    (by rw [sc,tc,hcard,hTcard]; push_cast; linarith) nz' upp rich
  obtain ⟨G,hG,hdeg,tr⟩ := curve_trace T offT G' d hG' hd'
  rw [tr,sc] at hc'
  have hcapture := hc'
  let s := (Finset.univ : Finset (Fin n)).image (fun i => arg (zeroIx i))
  let anchor (t : ℝ) : ℝ² := WithLp.toLp 2 ![t^k,t^(k+1)]
  have anchor_eq (i : Fin n) : Pt (zeroIx i) = anchor (arg (zeroIx i)) := by
    ext v
    fin_cases v
    · change rad k e (zeroIx i) = arg (zeroIx i) ^ k
      simp [rad,zeroIx]
    · change arg (zeroIx i) * rad k e (zeroIx i) = arg (zeroIx i) ^ (k+1)
      simp [rad,zeroIx,pow_succ,mul_comm]
  have Timage : T = s.image anchor := by
    simp only [T,s,Finset.image_image,Function.comp_def,anchor_eq]
  have limit := sparse_bound G Dg k (by dsimp [k]; omega) hG hdeg s
  have small : (T.filter fun u => eval (fun i => u i) G = 0).card ≤ (k+1)*Dg := by
    rw [Timage, Finset.filter_image]
    exact Finset.card_image_le.trans limit
  have hm' : (((k+1)*Dg : ℕ) : ℝ) < m*c := (div_lt_iff₀ hc).mp hm
  have hmn : (m : ℝ) ≤ (n*4 : ℕ) := by exact_mod_cast (show m ≤ n*4 by dsimp [n]; omega)
  have hstrict := hm'.trans_le (mul_le_mul_of_nonneg_right hmn hc.le)
  rw [hcard] at hcapture
  have hle : c * ((n*4 : ℕ) : ℝ) ≤ (((k+1)*Dg : ℕ) : ℝ) := hcapture.trans (by exact_mod_cast small)
  exact (not_lt_of_ge hle) (by simpa [mul_comm] using hstrict)
end
end OriginCircleCounterexample
#print axioms OriginCircleCounterexample.refute_genuine_H2

#print axioms OriginCircleCounterexample.refute_H2
