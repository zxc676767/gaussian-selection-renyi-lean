import Short9Dual

/-! The cubic drift estimate reaches score three on the shorter
interval determined by the lower bound 13/5 on the score minus price. -/
noncomputable section
open Real MeasureTheory Set Filter ProbabilityTheory
open scoped Topology
namespace Selection


def short9InnerB (d : ℝ) := 1.32-d
def short9InnerC (d : ℝ) := 1.25-d
def short9InnerP (d a : ℝ) := short9InnerB d + short9InnerC d*a + a^2

theorem short9_inner_pos {d : ℝ} (h0 : 0 ≤ d) (hd : d ≤ 0.85) (a : ℝ) :
    0 ≤ short9InnerP d a ∧ 0 ≤ short9InnerB d + 2*short9InnerC d*a + 3*a^2 := by
  have h : (short9InnerC d)^2 ≤ 3*short9InnerB d := by
    unfold short9InnerB short9InnerC
    linarith only [hd,h0,pow_le_pow_left₀ h0 hd 2]
  have hb : 0 ≤ short9InnerB d := by unfold short9InnerB; linarith only [hd]
  unfold short9InnerP
  constructor
  · linarith only [h,hb,sq_nonneg (2*a+short9InnerC d)]
  linarith only [h,sq_nonneg (3*a+short9InnerC d)]

theorem short9_inner_left {d m a : ℝ} (h0 : 0 ≤ d) (hd : d ≤ 0.85) (hm : 3 ≤ m)
    (ha : a ≤ 0) :
    6 - 2*m*d + m*a ≤ (1+1.6*(m-d))*short9InnerP d a := by
  have ha' : 0 ≤ 2.112+0.4*d+(1-1.6*d)*a+1.6*a^2 := by
    linarith only [sq_nonneg (a+0.4),ha,h0,mul_nonpos_of_nonneg_of_nonpos h0 ha]
  have hw : 0 ≤ 1.656-1.912*d+1.6*d^2+(4.25-7.8*d+1.6*d^2)*a+
      (5.8-1.6*d)*a^2 := by
    have h : 0 ≤ (-7.8*d+1.6*d^2)*a := by
      exact mul_nonneg_of_nonpos_of_nonpos
        (by linarith only [h0,mul_le_mul_of_nonneg_left hd h0]) ha
    linarith only [h,sq_nonneg (a+0.48),sq_nonneg (d-0.6),ha,h0,sq_nonneg d,
      mul_le_mul_of_nonneg_right hd (sq_nonneg a)]
  unfold short9InnerP short9InnerB short9InnerC
  linear_combination mul_nonneg (sub_nonneg.mpr hm) ha' + hw

set_option maxHeartbeats 700000 in
theorem short9_inner_right {d m a : ℝ} (h0 : 0 ≤ d) (hd : d ≤ 0.85) (hm : 3 ≤ m)
    (ha : 0 ≤ a) :
    (1+1.6*a)*(6-2*m*d+m*a) ≤ (1+1.6*(m-d)+1.6*a)*short9InnerP d a := by
  have ha' : 0 ≤ 2.112+0.4*d+(1+1.6*d)*a := by positivity
  let A := 4.6-3.2*d
  let B := -3.638+0.2*d+1.6*d^2
  let C := 1.656-1.912*d+1.6*d^2
  have hA : 0 < A := by unfold A;linarith only [hd]
  have hk : B^2 ≤ 4*A*C := by
    unfold A B C
    linarith only [mul_le_mul_of_nonneg_right hd (sq_nonneg d),
      mul_le_mul_of_nonneg_right hd (pow_nonneg h0 3),sq_nonneg (d-0.61),sq_nonneg d,h0]
  have h : 0 ≤ A*a^2+B*a+C := by
    apply le_of_mul_le_mul_left _ hA
    linarith only [hk,sq_nonneg (2*A*a+B)]
  unfold short9InnerP short9InnerB short9InnerC
  unfold A B C at h
  linear_combination mul_nonneg (sub_nonneg.mpr hm) ha' + h +
    (8/5)*mul_nonneg ha (sq_nonneg (a-0.5))

theorem short9_inner_cost {m d : ℝ} (hu : m ≤ 3.75) (h0 : 0 ≤ d) (hd : d ≤ 0.85) :
    short9InnerB d+2*short9InnerC d*d-3*d^2+m*d^3 + 0.4 ≤ 1.87 := by
  unfold short9InnerB short9InnerC
  linarith only [h0,mul_le_mul_of_nonneg_right hu (pow_nonneg h0 3),
    mul_nonneg (sq_nonneg (d-0.2)) (show 0 ≤ 14/15-d by linarith only [hd])]

variable {n : ℕ} {p v : Fin n → ℝ} {x z : ℝ}


theorem short9_inner_mode (hp : Law p) (hv : ∀ i, 0 < p i → v i ≤ 0)
    (ht : ∃ i, 0 < p i ∧ v i = 0) (hx : 0 ≤ x) (hm : 3 ≤ gaussianM p v x)
    (hy : 2.6 ≤ gaussianM p v x-x) (_hz0 : 0 ≤ z)
    (hz : gaussianReverseSum p v (z-x) = millsL z) :
    1.6 ≤ millsL (z-x) ∧ gaussianM p v x-millsL z ≤ 0.85 := by
  have hd := gap8_distance_one hp ht hx hz
  have hl : 2 ≤ millsL z := by linarith only [hd,hm]
  have hz15 : 3/2 ≤ z := by
    by_contra! h
    have hw := millsL_strict h
    unfold millsL at hw hl
    linarith only [hw,hl,moment_short_three_halves]
  have hw := (gaussianOmega_strictAnti.antitone hz15).trans_lt moment_short_three_halves
  have hle : 1.45 ≤ millsL (z-x) := by
    unfold millsL at hd ⊢
    linarith only [hy,hd,hw,gaussianOmega_pos (z-x)]
  have hs := gap8_mid_square (d := 0.87) (k := 1.24) (by norm_num) (by norm_num)
    hv hz hle (by linarith only [hl])
  have hh := gap8_distance hp ht hx (by norm_num) hs
  have hd' : gaussianM p v x-millsL z ≤ 0.9 := by
    linarith only [hh,sq_nonneg (gaussianM p v x-millsL z-0.9)]
  have hz2 : 2 ≤ z := by
    by_contra! h
    have hw' := millsL_strict h
    have h2 : 2.1 ≤ millsL z := by linarith only [hm,hd']
    unfold millsL at hw' h2
    linarith only [hw',h2,moment_short_two]
  have hr : 1.6 ≤ millsL (z-x) := by
    unfold millsL at hd' ⊢
    linarith only [hy,hd',gaussianOmega_strictAnti.antitone hz2,moment_short_two,
      gaussianOmega_pos (z-x)]
  refine ⟨hr,?_⟩
  have hs' := gap8_mid_square (d := 0.91) (k := 1.4) (by norm_num) (by norm_num)
    hv hz hr (by linarith only [hm,hd'])
  have hh' := gap8_distance hp ht hx (by norm_num) hs'
  linarith only [hh',sq_nonneg (gaussianM p v x-millsL z-0.85)]

variable {m : ℝ}

theorem short9_inner_asym_drift (hv : ∀ i, 0 < p i → v i ≤ 0)
    (hz : gaussianReverseSum p v (z-x) = millsL z) (hle : 1.6 ≤ millsL (z-x))
    (hm : 3 ≤ m) (hl : millsL z ≤ m) (hd : m-millsL z ≤ 0.85) (t : ℝ) :
    let a := millsL t-millsL z
    let d := m-millsL z
    (6-2*m*d+m*a)*a^2 ≤ a*short9InnerP d a*(millsL t-gaussianReverseSum p v (t-x)) := by
  let a := millsL t-millsL z
  let L := millsL z
  let H := gaussianReverseSum p v (t-x)
  let d := m-millsL z
  have hd0 := sub_nonneg.mpr hl
  have hP : 0 ≤ short9InnerP d a := (short9_inner_pos hd0 hd a).1
  change (6-2*m*d+m*a)*a^2 ≤ a*short9InnerP d a*(millsL t-H)
  have haL : millsL t = a+L := by unfold a L;ring
  have hdL : L = m-d := by unfold d L;ring
  rcases le_total t z with ht|ht
  · have ha : a ≤ 0 := sub_nonpos.mpr (millsL_strict.monotone ht)
    have hsum : (1-1.6*a)*L ≤ H := by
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
      have hm : (t-z)*millsL (z-x-v i) ≤ 1.6*a := by
        apply (mul_le_mul_of_nonpos_left hu (sub_nonpos.mpr ht)).trans
        linear_combination (8/5)*ht'
      unfold millsL at hm
      linarith! only [htang,mul_le_mul_of_nonneg_right hm (gaussianOmega_pos (z-x-v i)).le]
    have hu : millsL t-H ≤ a*(1+1.6*(m-d)) := by
      rw [haL,hdL]
      rw [hdL] at hsum
      linarith only [hsum]
    refine le_trans ?_ (mul_le_mul_of_nonpos_left hu (mul_nonpos_of_nonpos_of_nonneg ha hP))
    linear_combination mul_le_mul_of_nonneg_right (short9_inner_left hd0 hd hm ha) (sq_nonneg a)
  have ha : 0 ≤ a := sub_nonneg.mpr (millsL_strict.monotone ht)
  have hsum : (1+1.6*a)*H ≤ L := by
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
    have hm : 1.6*a ≤ (t-z)*millsL (t-x-v i) := by
      apply le_trans _ (mul_le_mul_of_nonneg_left hu (sub_nonneg.mpr ht))
      linear_combination (8/5)*ht'
    unfold millsL at hm
    linarith! only [htang,mul_le_mul_of_nonneg_right hm (gaussianOmega_pos (t-x-v i)).le]
  have hu : a*(1+1.6*(m-d)+1.6*a) ≤ (1+1.6*a)*(millsL t-H) := by
    rw [haL,hdL]
    rw [hdL] at hsum
    linarith only [hsum]
  apply le_of_mul_le_mul_right _ (show 0 < 1+1.6*a by positivity)
  linear_combination mul_le_mul_of_nonneg_right (short9_inner_right hd0 hd hm ha) (sq_nonneg a) +
    mul_le_mul_of_nonneg_left hu (mul_nonneg ha hP)

theorem short9_inner_asym_test (hv : ∀ i, 0 < p i → v i ≤ 0)
    (hz : gaussianReverseSum p v (z-x) = millsL z) (hle : 1.6 ≤ millsL (z-x))
    (hm : 3 ≤ m) (hl : millsL z ≤ m) (hd : m-millsL z ≤ 0.85) :
    let d := m-millsL z
    Gap8Bound p v x (fun t =>
      let a := millsL t-millsL z
      m*a^3+(3-2*m*d)*a^2-short9InnerB d-2*short9InnerC d*a) := by
  intro d
  let a := fun t => millsL t-millsL z
  have ha : Continuous a := gap8_l_cont.sub continuous_const
  have hg : Gap8Growth a := gap8_center_growth z
  refine gap8_neg (d := fun t => (short9InnerB d+2*short9InnerC d*a t+3*(a t)^2)*millsV t)
    (hg.mul (((gap8_const (short9InnerB d)).add ((gap8_const (short9InnerC d)).mul hg)).add (hg.pow 2)))
    (((continuous_const.add (continuous_const.mul ha)).add
      (continuous_const.mul (ha.pow 2))).mul gap8_v_cont) ?_ ?_
  · intro t
    have h1 : HasDerivAt a (millsV t) t := (millsL_deriv t).sub_const _
    convert h1.mul (((hasDerivAt_const t (short9InnerB d)).add (h1.const_mul (short9InnerC d))).add
      (h1.pow 2)) using 1
    push_cast
    ring
  intro t
  have hdr := short9_inner_asym_drift hv hz hle hm hl hd t
  have hpos := (short9_inner_pos (sub_nonneg.mpr hl) hd (a t)).2
  dsimp only [a,d,short9InnerP] at hpos hdr ⊢
  linear_combination hdr + mul_le_mul_of_nonneg_left (millsV_lt_one t).le hpos


def short9InnerAdjust (m d : ℝ) := -(m*d^2)+6*d-2*short9InnerC d

theorem short9_inner_omega {x a : ℝ} {k : ℕ} (hx : 0 < x) (ha : 0 < a)
    (hk : -(x^2)/2 ≤ k*(-1/8))
    (hb : (x+a)*((39895/100000:ℝ)*(8825/10000)^k) < a*x) :
    gaussianOmega x < a := by
  have hw := gaussianPhi_mul_omega x
  have hw' := gaussianPhi_mul_omega (-x)
  rw [strong_pdf_id] at hw
  rw [strong_pdf_id,neg_sq] at hw'
  have hpow : exp (-(x^2)/2) ≤ (8825/10000)^k := by
    apply (exp_le_exp.mpr hk).trans
    rw [exp_nat_mul]
    exact pow_le_pow_left₀ (exp_pos _).le moment_short_exp.le k
  have hd := mul_le_mul moment_short_zero.le
    hpow (by positivity) (by norm_num)
  have hm := millsL_pos (-x)
  unfold millsL at hm
  have ht : x*gaussianPhi (-x) < gaussianPhi x * gaussianOmega x := by
    linarith [mul_pos hm (gaussianPhi_pos (-x))]
  apply lt_of_mul_lt_mul_left _ (gaussianPhi_pos x).le
  apply lt_of_mul_lt_mul_left _ hx.le
  have h : (x+a)*(gaussianPhi x * gaussianOmega x) < a*x := by
    rw [hw]
    exact (mul_le_mul_of_nonneg_left hd (by positivity)).trans_lt hb
  linarith only [h, mul_lt_mul_of_pos_left ht ha,
    congrArg (fun y => x*a*y) (triad_phi_add_neg x)]

set_option maxHeartbeats 1900000 in
theorem short9_inner_correction {m : ℝ} (hm : 3 ≤ m) (t : ℝ) :
    m*(gaussianOmega t * millsQ t) + (3*m*(millsL t-m)+3)*(1-millsV t) ≤ 0.4 := by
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
  rcases le_total (millsL t) 2 with he|he
  · have hu : m*(4*millsL t-3*m)+3 ≤ 0 := by
      linarith only [mul_le_mul_of_nonneg_left he hm0.le,hm,
        mul_le_mul_of_nonneg_left hm hm0.le]
    exact le_trans (mul_nonpos_of_nonpos_of_nonneg hu (mul_pos h0 hw).le) (by norm_num)
  rcases le_total (millsL t) 2.056 with hd|hd
  · have hu : m*(4*millsL t-3*m)+3 ≤ 0.7 := by
      have ha := mul_nonneg (sub_nonneg.mpr hm)
        (show 0 ≤ 3*m+9-4*millsL t by linarith only [hm,hd])
      linarith only [ha,hd]
    have hz : 3/2 ≤ t := by
      by_contra! hbad
      have hlt := millsL_strict hbad
      unfold millsL at hlt he
      linarith only [hlt,he,moment_short_three_halves]
    have hcut : gaussianOmega t ≤ 14/100 :=
      (gaussianOmega_strictAnti.antitone hz).trans moment_short_three_halves.le
    linarith only [mul_le_mul_of_nonneg_right hu (mul_pos h0 hw).le,
      mul_le_mul hd hcut hw.le (by norm_num)]
  rcases le_total (millsL t) 2.3 with hu0|hu0
  · have hv : m*(4*millsL t-3*m)+3 ≤ 0.7*(millsL t)^2 := by
      have ha := mul_nonneg (sub_nonneg.mpr hm)
        (show 0 ≤ 3*m+9-4*millsL t by linarith only [hm,hu0])
      linarith only [ha,hu0,sq_nonneg (millsL t-2.3)]
    have hcut := gap8_cube_cut (u := 2) (a := 56/1000)
      (by norm_num) (by norm_num) moment_short_two.le
      (show 2+0.056 ≤ millsL t by linarith)
    linarith only [mul_le_mul_of_nonneg_right hv (mul_pos h0 hw).le,hcut]
  rcases le_total (millsL t) 2.506 with hu1|hu1
  · have hv : m*(4*millsL t-3*m)+3 ≤ 0.97*(millsL t)^2 := by
      have ha := mul_nonneg (sub_nonneg.mpr hm)
        (show 0 ≤ 3*m+9-4*millsL t by linarith only [hm,hu1])
      linarith only [ha,hu1,sq_nonneg (millsL t-2.506)]
    have hcut := gap8_cube_cut (u := 2.244) (a := 0.0335)
      (by norm_num) (by norm_num) (short9_inner_omega (k := 20) (by norm_num) (by norm_num) (by norm_num) (by norm_num)).le
      (show 2.244+0.056 ≤ millsL t by linarith)
    linarith only [mul_le_mul_of_nonneg_right hv (mul_pos h0 hw).le,hcut]
  rcases le_total (millsL t) 2.7 with hu2|hu2
  · have hv : m*(4*millsL t-3*m)+3 ≤ 1.16*(millsL t)^2 := by
      have ha := mul_nonneg (sub_nonneg.mpr hm)
        (show 0 ≤ 3*m+9-4*millsL t by linarith only [hm,hu2])
      linarith only [ha,hu2,sq_nonneg (millsL t-2.7)]
    have hcut := gap8_cube_cut (u := 2.45) (a := 0.0202)
      (by norm_num) (by norm_num) (short9_inner_omega (k := 24) (by norm_num) (by norm_num) (by norm_num) (by norm_num)).le
      (show 2.45+0.056 ≤ millsL t by linarith)
    linarith only [mul_le_mul_of_nonneg_right hv (mul_pos h0 hw).le,hcut]
  rcases le_total (millsL t) 3 with hu3|hu3
  · have hv : m*(4*millsL t-3*m)+3 ≤ 1.34*(millsL t)^2 := by
      have ha := mul_nonneg (sub_nonneg.mpr hm)
        (show 0 ≤ 3*m+9-4*millsL t by linarith only [hm,hu3])
      linarith only [ha,hu3,sq_nonneg (millsL t-3)]
    have hcut := gap8_cube_cut (u := 2.644) (a := 0.014)
      (by norm_num) (by norm_num) (short9_inner_omega (k := 27) (by norm_num) (by norm_num) (by norm_num) (by norm_num)).le
      (show 2.644+0.056 ≤ millsL t by linarith)
    linarith only [mul_le_mul_of_nonneg_right hv (mul_pos h0 hw).le,hcut]

  have hv : m*(4*millsL t-3*m)+3 ≤ 1.67*(millsL t)^2 := by
    linarith only [sq_nonneg (3*m-2*millsL t),
      pow_le_pow_left₀ (show (0:ℝ) ≤ 3 by norm_num) hu3 2]
  have hcut := gap8_cube_cut (u := 2.944) (a := 0.006)
    (by norm_num) (by norm_num) (short9_inner_omega (k := 34) (by norm_num)
      (by norm_num) (by norm_num) (by norm_num)).le
    (show 2.944+0.056 ≤ millsL t by linarith)
  linarith only [mul_le_mul_of_nonneg_right hv (mul_pos h0 hw).le,hcut]

theorem short9_inner_scalar {m l : ℝ} (hm : 3 ≤ m) (hu : m ≤ 3.75) (hl : l ≤ m)
    (hd : m-l ≤ 0.85) (t : ℝ) :
    let a := millsL t-l
    let d := m-l
    let s := millsL t-m
    m*s^3 + 4*s^2 + m*(gaussianOmega t * millsQ t) + (3*m*s+4)*(1-millsV t) - 7/4 +
      (-1 * millsQ t + ((short9InnerAdjust m d+2*m)*millsL t+
        (-(short9InnerAdjust m d)*m-m^2-1.12))) ≤
      m*a^3+(3-2*m*d)*a^2-short9InnerB d-2*short9InnerC d*a := by
  dsimp only [short9InnerAdjust]
  have hm0 : 0 ≤ m := by linarith only [hm]
  have hq : millsQ t = (millsL t)^2-millsV t := rfl
  linear_combination short9_inner_correction hm t + short9_inner_cost hu (sub_nonneg.mpr hl) hd +
    mul_nonneg (mul_nonneg hm0 (sub_nonneg.mpr hl)) (sq_nonneg (millsL t-m)) - hq

set_option maxHeartbeats 900000 in
theorem short9_inner_four (hp : Law p) (hv : ∀ i, 0 < p i → v i ≤ 0)
    (ht : ∃ i, 0 < p i ∧ v i = 0) (hx : 0 ≤ x)
    (hm : 3 ≤ gaussianM p v x) (hu : gaussianM p v x ≤ 3.75)
    (hy : 2.6 ≤ gaussianM p v x-x) :
    gaussianM p v x * deriv (deriv (gaussianM p v)) x + 1/200 ≤ 2*(deriv (gaussianM p v) x)^2 := by
  let m := gaussianM p v x
  have hm0 : 0 ≤ m := by unfold m;linarith only [hm]
  obtain ⟨z,hz0,hz⟩ := gap8_mode ht hx
  obtain ⟨hle,hd⟩ := short9_inner_mode hp hv ht hx hm hy hz0 hz
  have hl := localCut_mode_bound hp v x z hz.symm.le
  have hs := short9_inner_asym_test hv hz hle hm hl hd
  have hb := ((gap8_q_bound p v x).scale hm0).add hs
  let C := short9InnerAdjust m (m-millsL z)
  have he := (gap8_objective_value hp v x).add (((gap8_value_quad hp v x).scale (-1)).add
    (((gap8_value_ell hp v x).scale (C+2*m)).add (gap8_value hp v x (-C*m-m^2-1.12))))
  have hval := fun hb => Gap8Bound.value hb hp ht hx he
  have h := hval (hb.mono (by
    intro t
    dsimp only [C,m,gap8Objective,gap8Third,millsQ]
    rw [gap8_sharp_algebra,add_assoc]
    exact add_le_add le_rfl (short9_inner_scalar hm hu hl hd t)))
  unfold m at h
  linarith only [h,sq_nonneg (deriv (gaussianM p v) x-0.75)]

theorem short9_inner_gap (hp : Law p) (hv : ∀ i, 0 < p i → v i ≤ 0)
    (ht : ∃ i, 0 < p i ∧ v i = 0) (hx : 0 ≤ x)
    (hm : 3 ≤ gaussianM p v x)
    (hy : 13/5 ≤ gaussianM p v x-x) :
    gaussianM p v x * deriv (deriv (gaussianM p v)) x + 1/200 ≤
      2*(deriv (gaussianM p v) x)^2 := by
  rcases le_total (gaussianM p v x) 3.75 with h|h
  · exact short9_inner_four hp hv ht hx hm h (by linarith only [hy])
  rcases le_total (gaussianM p v x) 5 with hu|hu
  · exact short9_dual_four hp hv ht hx h hu (by linarith only [hy])
  linarith only [gap8_five hp hv ht hx hu (by linarith only [hy])]

end Selection