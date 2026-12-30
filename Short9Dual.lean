import Short9Region

/-! A second tangent to twice the squared curvature, at c = 3/4.
The cubic drift has an additional displacement term; in the bounded
score interval its cost is controlled by a third-degree inequality. -/
noncomputable section
open Real MeasureTheory Set Filter ProbabilityTheory
open scoped Topology
namespace Selection


def short9DualB (d : ℝ) := 1.475-1.3*d
def short9DualC (d : ℝ) := 1.35-1.4*d
def short9DualP (d a : ℝ) := short9DualB d + short9DualC d*a + a^2

theorem short9_dual_pos {d : ℝ} (h0 : 0 ≤ d) (hd : d ≤ 0.85) (a : ℝ) :
    0 ≤ short9DualP d a ∧ 0 ≤ short9DualB d + 2*short9DualC d*a + 3*a^2 := by
  have h : (short9DualC d)^2 ≤ 3*short9DualB d := by
    unfold short9DualB short9DualC
    linarith only [hd,h0,pow_le_pow_left₀ h0 hd 2]
  have hb : 0 ≤ short9DualB d := by unfold short9DualB; linarith only [hd]
  unfold short9DualP
  constructor
  · linarith only [h,hb,sq_nonneg (2*a+short9DualC d)]
  linarith only [h,sq_nonneg (3*a+short9DualC d)]

theorem short9_dual_left {d m a : ℝ} (h0 : 0 ≤ d) (hd : d ≤ 0.85) (hm : 3.75 ≤ m)
    (ha : a ≤ 0) :
    6 - 2*m*d + m*a ≤ (1+0.92*(m-d))*short9DualP d a := by
  have ha' : 0 ≤ 1.357+0.804*d+(0.242-1.288*d)*a+0.92*a^2 := by
    linarith only [sq_nonneg (a+0.2),ha,h0,mul_nonpos_of_nonneg_of_nonpos h0 ha]
  have hw : 0 ≤ 0.56375+0.358*d+1.196*d^2+(2.2575-7.472*d+1.288*d^2)*a+
      (4.45-0.92*d)*a^2 := by
    have h : 0 ≤ (-7.472*d+1.288*d^2)*a := by
      exact mul_nonneg_of_nonpos_of_nonpos
        (by linarith only [h0,mul_le_mul_of_nonneg_left hd h0]) ha
    linarith only [h,sq_nonneg (a+0.35),ha,h0,sq_nonneg d,
      mul_le_mul_of_nonneg_right hd (sq_nonneg a)]
  unfold short9DualP short9DualB short9DualC
  linear_combination mul_nonneg (sub_nonneg.mpr hm) ha' + hw

set_option maxHeartbeats 700000 in
theorem short9_dual_right {d m a : ℝ} (h0 : 0 ≤ d) (hd : d ≤ 0.85) (hm : 3.75 ≤ m)
    (ha : 0 ≤ a) :
    (1+0.92*a)*(6-2*m*d+m*a) ≤ (1+0.92*(m-d)+0.92*a)*short9DualP d a := by
  have ha' : 0 ≤ 1.357+0.804*d+(0.242+0.552*d)*a := by positivity
  let A := 3.346-2.208*d
  let B := -2.2367-1.768*d+1.288*d^2
  let C := 0.56375+0.358*d+1.196*d^2
  have hA : 0 < A := by unfold A;linarith only [hd]
  have hk : B^2 ≤ 4*A*C := by
    unfold A B C
    linarith only [mul_le_mul_of_nonneg_right hd (sq_nonneg d),
      mul_le_mul_of_nonneg_right hd (pow_nonneg h0 3),sq_nonneg (d-0.5),sq_nonneg d,h0]
  have h : 0 ≤ A*a^2+B*a+C := by
    apply le_of_mul_le_mul_left _ hA
    linarith only [hk,sq_nonneg (2*A*a+B)]
  unfold short9DualP short9DualB short9DualC
  unfold A B C at h
  linear_combination mul_nonneg (sub_nonneg.mpr hm) ha' + h +
    (23/25)*mul_nonneg ha (sq_nonneg (a-0.6))

theorem short9_dual_cost {m d : ℝ} (hu : m ≤ 5) (h0 : 0 ≤ d) (hd : d ≤ 0.85) :
    short9DualB d+2*short9DualC d*d-3*d^2+m*d^3 + 0.28 ≤ 1.87 := by
  unfold short9DualB short9DualC
  linarith only [h0,mul_le_mul_of_nonneg_right hu (pow_nonneg h0 3),
    mul_nonneg (sq_nonneg (d-0.15)) (show 0 ≤ 0.86-d by linarith only [hd])]

variable {n : ℕ} {p v : Fin n → ℝ} {x z : ℝ}

theorem short9_dual_elasticity : 0.92 ≤ millsL 0.32 := by
  have hh := gaussianPhi_mul_omega 0.32
  rw [strong_pdf_id] at hh
  have hu := mul_le_mul_of_nonneg_right (strong_CDF_ceil (show (0:ℝ) < 0.32 by norm_num)).le
    (gaussianOmega_pos 0.32).le
  have he : 0.948 ≤ exp (-((0.32:ℝ)^2)/2) := by
    linarith only [add_one_le_exp (-((0.32:ℝ)^2)/2)]
  unfold millsL
  linarith only [hh,hu,mul_le_mul (strong_omega_zero.1.le) he (by norm_num)
    (show 0 ≤ gaussianOmega 0/2 by linarith only [strong_omega_zero.1])]

theorem short9_dual_mode (hp : Law p) (hv : ∀ i, 0 < p i → v i ≤ 0)
    (ht : ∃ i, 0 < p i ∧ v i = 0) (hx : 0 ≤ x) (hm : 3.75 ≤ gaussianM p v x)
    (hy : 1.25 ≤ gaussianM p v x-x) (_hz0 : 0 ≤ z)
    (hz : gaussianReverseSum p v (z-x) = millsL z) :
    0.92 ≤ millsL (z-x) ∧ gaussianM p v x-millsL z ≤ 0.85 := by
  have hd := gap8_distance_one hp ht hx hz
  have hl : 2.75 ≤ millsL z := by linarith only [hd,hm]
  have hz25 : 5/2 ≤ z := by
    by_contra! h
    have hw := millsL_strict h
    unfold millsL at hw hl
    linarith only [hw,hl,moment_short_five_halves]
  have hw := (gaussianOmega_strictAnti.antitone hz25).trans_lt moment_short_five_halves
  have hle : 0.79 ≤ millsL (z-x) := by
    apply le_trans _ (millsL_strict.monotone (show 0 ≤ z-x by
      unfold millsL at hd
      linarith only [hy,hd,hw]))
    unfold millsL
    linarith only [strong_omega_zero.1]
  have hs := gap8_mid_square (d := 0.63) (k := 1.23) (by norm_num) (by norm_num)
    hv hz hle (by linarith only [hl])
  have hh := gap8_distance hp ht hx (by norm_num) hs
  have hd' : gaussianM p v x-millsL z ≤ 0.91 := by
    linarith only [hh,sq_nonneg (gaussianM p v x-millsL z-0.91)]
  have hr : 0.92 ≤ millsL (z-x) := by
    apply short9_dual_elasticity.trans (millsL_strict.monotone ?_)
    unfold millsL at hd'
    linarith only [hy,hd',hw]
  refine ⟨hr,?_⟩
  have hs' := gap8_mid_square (d := 0.695) (k := 1.45) (by norm_num) (by norm_num)
    hv hz hr (by linarith only [hm,hd'])
  have hh' := gap8_distance hp ht hx (by norm_num) hs'
  linarith only [hh',sq_nonneg (gaussianM p v x-millsL z-0.85)]

variable {m : ℝ}

theorem short9_dual_asym_drift (hv : ∀ i, 0 < p i → v i ≤ 0)
    (hz : gaussianReverseSum p v (z-x) = millsL z) (hle : 0.92 ≤ millsL (z-x))
    (hm : 3.75 ≤ m) (hl : millsL z ≤ m) (hd : m-millsL z ≤ 0.85) (t : ℝ) :
    let a := millsL t-millsL z
    let d := m-millsL z
    (6-2*m*d+m*a)*a^2 ≤ a*short9DualP d a*(millsL t-gaussianReverseSum p v (t-x)) := by
  let a := millsL t-millsL z
  let L := millsL z
  let H := gaussianReverseSum p v (t-x)
  let d := m-millsL z
  have hd0 := sub_nonneg.mpr hl
  have hP : 0 ≤ short9DualP d a := (short9_dual_pos hd0 hd a).1
  change (6-2*m*d+m*a)*a^2 ≤ a*short9DualP d a*(millsL t-H)
  have haL : millsL t = a+L := by unfold a L;ring
  have hdL : L = m-d := by unfold d L;ring
  rcases le_total t z with ht|ht
  · have ha : a ≤ 0 := sub_nonpos.mpr (millsL_strict.monotone ht)
    have hsum : (1-0.92*a)*L ≤ H := by
      unfold L
      rw [← hz]
      unfold H gaussianReverseSum
      rw [Finset.mul_sum]
      apply Finset.sum_le_sum
      intro i hi
      have htang := long_omega_tangent (z-x-v i) (t-x-v i)
      rw [(gaussianOmega_deriv _).deriv] at htang
      have hu := hle.trans (millsL_strict.monotone ((le_sub_self_iff _).mpr (hv i (mem_positiveSupport.mp hi))))
      have ht' : t-z ≤ a := by
        unfold a millsL
        linarith! only [gaussianOmega_strictAnti.antitone ht]
      have hm : (t-z)*millsL (z-x-v i) ≤ 0.92*a := by
        apply (mul_le_mul_of_nonpos_left hu (sub_nonpos.mpr ht)).trans
        linear_combination (23/25)*ht'
      unfold millsL at hm
      linarith! only [htang,mul_le_mul_of_nonneg_right hm (gaussianOmega_pos (z-x-v i)).le]
    have hu : millsL t-H ≤ a*(1+0.92*(m-d)) := by
      rw [haL,hdL]
      rw [hdL] at hsum
      linarith only [hsum]
    refine le_trans ?_ (mul_le_mul_of_nonpos_left hu (mul_nonpos_of_nonpos_of_nonneg ha hP))
    linear_combination mul_le_mul_of_nonneg_right (short9_dual_left hd0 hd hm ha) (sq_nonneg a)
  have ha : 0 ≤ a := sub_nonneg.mpr (millsL_strict.monotone ht)
  have hsum : (1+0.92*a)*H ≤ L := by
    unfold L
    rw [← hz]
    unfold H gaussianReverseSum
    rw [Finset.mul_sum]
    apply Finset.sum_le_sum
    intro i hi
    have htang := long_omega_tangent (t-x-v i) (z-x-v i)
    rw [(gaussianOmega_deriv _).deriv] at htang
    have hu := hle.trans (millsL_strict.monotone (show z-x ≤ t-x-v i by
      linarith! only [ht,hv i (mem_positiveSupport.mp hi)]))
    have ht' : a ≤ t-z := by
      unfold a millsL
      linarith! only [gaussianOmega_strictAnti.antitone ht]
    have hm : 0.92*a ≤ (t-z)*millsL (t-x-v i) := by
      apply le_trans _ (mul_le_mul_of_nonneg_left hu (sub_nonneg.mpr ht))
      linear_combination (23/25)*ht'
    unfold millsL at hm
    linarith! only [htang,mul_le_mul_of_nonneg_right hm (gaussianOmega_pos (t-x-v i)).le]
  have hu : a*(1+0.92*(m-d)+0.92*a) ≤ (1+0.92*a)*(millsL t-H) := by
    rw [haL,hdL]
    rw [hdL] at hsum
    linarith only [hsum]
  apply le_of_mul_le_mul_right _ (show 0 < 1+0.92*a by positivity)
  linear_combination mul_le_mul_of_nonneg_right (short9_dual_right hd0 hd hm ha) (sq_nonneg a) +
    mul_le_mul_of_nonneg_left hu (mul_nonneg ha hP)

theorem short9_dual_asym_test (hv : ∀ i, 0 < p i → v i ≤ 0)
    (hz : gaussianReverseSum p v (z-x) = millsL z) (hle : 0.92 ≤ millsL (z-x))
    (hm : 3.75 ≤ m) (hl : millsL z ≤ m) (hd : m-millsL z ≤ 0.85) :
    let d := m-millsL z
    Gap8Bound p v x (fun t =>
      let a := millsL t-millsL z
      m*a^3+(3-2*m*d)*a^2-short9DualB d-2*short9DualC d*a) := by
  intro d
  let a := fun t => millsL t-millsL z
  have ha : Continuous a := gap8_l_cont.sub continuous_const
  have hg : Gap8Growth a := gap8_center_growth z
  refine gap8_neg (d := fun t => (short9DualB d+2*short9DualC d*a t+3*(a t)^2)*millsV t)
    (hg.mul (((gap8_const (short9DualB d)).add ((gap8_const (short9DualC d)).mul hg)).add (hg.pow 2)))
    (((continuous_const.add (continuous_const.mul ha)).add
      (continuous_const.mul (ha.pow 2))).mul gap8_v_cont) ?_ ?_
  · intro t
    have h1 : HasDerivAt a (millsV t) t := (millsL_deriv t).sub_const _
    convert h1.mul (((hasDerivAt_const t (short9DualB d)).add (h1.const_mul (short9DualC d))).add
      (h1.pow 2)) using 1
    push_cast
    ring
  intro t
  have hdr := short9_dual_asym_drift hv hz hle hm hl hd t
  have hpos := (short9_dual_pos (sub_nonneg.mpr hl) hd (a t)).2
  dsimp only [a,d,short9DualP] at hpos hdr ⊢
  linear_combination hdr + mul_le_mul_of_nonneg_left (millsV_lt_one t).le hpos


def short9DualAdjust (m d : ℝ) := -(m*d^2)+6*d-2*short9DualC d

theorem short9_dual_correction {m : ℝ} (hm : 3.75 ≤ m) (t : ℝ) :
    m*(gaussianOmega t * millsQ t) + (3*m*(millsL t-m)+3)*(1-millsV t) ≤ 0.28 := by
  have hm0 : 0 < m := by linarith
  have h0 := millsL_pos t
  have hw := gaussianOmega_pos t
  have h : m*(gaussianOmega t * millsQ t) + (3*m*(millsL t-m)+3)*(1-millsV t)
      ≤ (m*(4*millsL t-3*m)+3)*(millsL t*gaussianOmega t) := by
    have hh := mul_nonneg (mul_pos hm0 hw).le (millsV_pos t).le
    unfold millsQ
    unfold millsV at hh ⊢
    linarith only [hh]
  refine h.trans ?_
  rcases le_total (millsL t) 2.6 with he|he
  · have hu : m*(4*millsL t-3*m)+3 ≤ 0 := by
      linarith only [mul_le_mul_of_nonneg_left he hm0.le,hm,
        mul_le_mul_of_nonneg_left hm hm0.le]
    exact le_trans (mul_nonpos_of_nonpos_of_nonneg hu (mul_pos h0 hw).le) (by norm_num)
  rcases le_total (millsL t) 3.25 with hd|hd
  · have hu : m*(4*millsL t-3*m)+3 ≤ 0.92*(millsL t)^2 := by
      have ha := mul_nonneg (sub_nonneg.mpr hm)
        (show 0 ≤ 3*m+11.25-4*millsL t by linarith only [hm,hd])
      linarith only [ha,hd,sq_nonneg (millsL t-3.25)]
    have hcut := gap8_cube_cut (u := 5/2) (a := 18/1000)
      (by norm_num) (by norm_num) moment_short_five_halves.le
      (show 5/2+0.056 ≤ millsL t by linarith)
    linarith only [mul_le_mul_of_nonneg_right hu (mul_pos h0 hw).le,hcut]
  have hu : m*(4*millsL t-3*m)+3 ≤ 1.62*(millsL t)^2 := by
    linarith only [sq_nonneg (3*m-2*millsL t),
      pow_le_pow_left₀ (show (0:ℝ) ≤ 3.25 by norm_num) hd 2]
  have hcut := gap8_cube_cut (u := 3.194) (a := 0.005)
    (by norm_num) (by norm_num) (gap8_cut_omega (k := 5) (by norm_num)
      (by norm_num) (by norm_num)) (show 3.194+0.056 ≤ millsL t by linarith)
  linarith only [mul_le_mul_of_nonneg_right hu (mul_pos h0 hw).le,hcut]

theorem short9_dual_scalar {m l : ℝ} (hm : 3.75 ≤ m) (hu : m ≤ 5) (hl : l ≤ m)
    (hd : m-l ≤ 0.85) (t : ℝ) :
    let a := millsL t-l
    let d := m-l
    let s := millsL t-m
    m*s^3 + 4*s^2 + m*(gaussianOmega t * millsQ t) + (3*m*s+4)*(1-millsV t) - 7/4 +
      (-1 * millsQ t + ((short9DualAdjust m d+2*m)*millsL t+
        (-(short9DualAdjust m d)*m-m^2-1.12))) ≤
      m*a^3+(3-2*m*d)*a^2-short9DualB d-2*short9DualC d*a := by
  dsimp only [short9DualAdjust]
  have hm0 : 0 ≤ m := by linarith only [hm]
  have hq : millsQ t = (millsL t)^2-millsV t := rfl
  linear_combination short9_dual_correction hm t + short9_dual_cost hu (sub_nonneg.mpr hl) hd +
    mul_nonneg (mul_nonneg hm0 (sub_nonneg.mpr hl)) (sq_nonneg (millsL t-m)) - hq

set_option maxHeartbeats 900000 in
theorem short9_dual_four (hp : Law p) (hv : ∀ i, 0 < p i → v i ≤ 0)
    (ht : ∃ i, 0 < p i ∧ v i = 0) (hx : 0 ≤ x)
    (hm : 3.75 ≤ gaussianM p v x) (hu : gaussianM p v x ≤ 5)
    (hy : 1.25 ≤ gaussianM p v x-x) :
    gaussianM p v x * deriv (deriv (gaussianM p v)) x + 1/200 ≤ 2*(deriv (gaussianM p v) x)^2 := by
  let m := gaussianM p v x
  have hm0 : 0 ≤ m := by unfold m;linarith only [hm]
  obtain ⟨z,hz0,hz⟩ := gap8_mode ht hx
  obtain ⟨hle,hd⟩ := short9_dual_mode hp hv ht hx hm hy hz0 hz
  have hl := localCut_mode_bound hp v x z hz.symm.le
  have hs := short9_dual_asym_test hv hz hle hm hl hd
  have hb := ((gap8_q_bound p v x).scale hm0).add hs
  let C := short9DualAdjust m (m-millsL z)
  have he := (gap8_objective_value hp v x).add (((gap8_value_quad hp v x).scale (-1)).add
    (((gap8_value_ell hp v x).scale (C+2*m)).add (gap8_value hp v x (-C*m-m^2-1.12))))
  have hval := fun hb => Gap8Bound.value hb hp ht hx he
  have h := hval (hb.mono (by
    intro t
    dsimp only [C,m,gap8Objective,gap8Third,millsQ]
    rw [gap8_sharp_algebra,add_assoc]
    exact add_le_add le_rfl (short9_dual_scalar hm hu hl hd t)))
  unfold m at h
  linarith only [h,sq_nonneg (deriv (gaussianM p v) x-0.75)]

end Selection