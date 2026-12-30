import Power10Scalar

/-! A global cubic barrier for the deficit of the Mills derivative.
All constants are rational. The initial estimate uses a cubic CDF majorant. -/
noncomputable section
open Real MeasureTheory Set Filter ProbabilityTheory
open scoped Topology
namespace Selection


theorem power10_pdf_limit {t : ℝ} (ht : 0 ≤ t) (hu : t ≤ 1) :
    exp (-(t^2)/2) ≤ 1-t^2/3 := by
  rw [neg_div,exp_neg,← one_div,div_le_iff₀ (exp_pos _)]
  have h : t^2 ≤ 1 := by nlinarith
  have hn : 0 ≤ 1-t^2/3 := by linarith
  linarith only [mul_le_mul_of_nonneg_left (add_one_le_exp (t^2/2)) hn,
    mul_le_mul_of_nonneg_left h (sq_nonneg t)]

theorem power10_phi_one : gaussianPhi 1 ≤ 77/90 := by
  let F := fun t : ℝ => gaussianPhi t - (2/5)*(t-t^3/9)
  have hd (t : ℝ) : HasDerivAt F
      (gaussianPDFReal 0 1 t - (2/5)*(1-t^2/3)) t := by
    unfold F
    convert (gaussianPhi_deriv t).sub (((hasDerivAt_id' t).sub
      (((hasDerivAt_id' t).pow 3).div_const 9)).const_mul (2/5)) using 1
    norm_num
    ring
  have hm : AntitoneOn F (Icc 0 1) := by
    apply antitoneOn_of_deriv_nonpos (convex_Icc _ _)
      (fun t _ => (hd t).continuousAt.continuousWithinAt)
      (fun t _ => (hd t).differentiableAt.differentiableWithinAt)
    intro t ht
    obtain ⟨hl,hu⟩ := interior_subset ht
    rw [(hd t).deriv,strong_pdf_id]
    exact sub_nonpos.mpr (mul_le_mul strong_omega_zero.2.le (power10_pdf_limit hl hu)
      (exp_pos _).le (by norm_num))
  have h := hm (left_mem_Icc.mpr zero_le_one) (right_mem_Icc.mpr zero_le_one) zero_le_one
  unfold F at h
  rw [short_phi_zero] at h
  linarith only [h]

theorem power10_l_one : 1.28 ≤ millsL 1 := by
  have hh := gaussianPhi_mul_omega 1
  rw [strong_pdf_id] at hh
  have hu := mul_le_mul_of_nonneg_right power10_phi_one (gaussianOmega_pos 1).le
  have he : 0.605 ≤ exp (-((1:ℝ)^2)/2) := by
    have ht : (0.605:ℝ)^2 ≤ exp (-((1:ℝ)^2)/2)^2 := by
      rw [sq (exp _),← exp_add,show -((1:ℝ)^2)/2 + -(1^2)/2 = -1 by norm_num,
        exp_neg,← one_div,le_div_iff₀ (exp_pos _)]
      linarith only [exp_one_lt_d9]
    nlinarith only [ht,exp_pos (-((1:ℝ)^2)/2)]
  unfold millsL
  linarith only [hh,hu,mul_le_mul strong_omega_zero.1.le he (by norm_num)
    (show 0 ≤ gaussianOmega 0/2 by linarith only [strong_omega_zero.1])]

def power10P (z : ℝ) := 2.67+3.35*z+3*z^2+1.8*z^3

def power10P' (z : ℝ) := 3.35+6*z+5.4*z^2

theorem power10_pdiff (z : ℝ) : HasDerivAt power10P (power10P' z) z := by
  have h := hasDerivAt_id' z
  unfold power10P power10P'
  convert (((h.const_mul 3.35).const_add 2.67).add
    ((h.pow 2).const_mul 3)).add ((h.pow 3).const_mul 1.8) using 1
  norm_num
  ring

theorem power10_barrier_pos {z : ℝ} (hz : 0 ≤ z) :
    0 < power10P z ∧ 0 < power10P' z := by
  unfold power10P power10P'
  constructor <;> positivity

theorem power10_barrier_one : power10P (millsL 1-1.28) * (1-millsV 1) < 1 := by
  have h1 : millsL 1 ≤ 1.2877 := by
    unfold millsL
    linarith only [moment_short_one]
  have h2 : 0 ≤ millsL 1-1.28 := sub_nonneg.mpr power10_l_one
  have h3 : millsL 1-1.28 ≤ 0.0077 := by linarith only [h1]
  have hp : power10P (millsL 1-1.28) ≤ 2.697 := by
    unfold power10P
    linarith only [h3,pow_le_pow_left₀ h2 h3 2,pow_le_pow_left₀ h2 h3 3]
  have hv : 1-millsV 1 ≤ 1.2877*0.2877 := by
    unfold millsV
    linarith only [mul_le_mul h1 moment_short_one.le (gaussianOmega_pos _).le (by norm_num)]
  exact (mul_le_mul hp hv (sub_nonneg.mpr (millsV_lt_one _).le)
    (by norm_num)).trans_lt (by norm_num)

set_option maxHeartbeats 1200000
theorem power10_barrier_alg {l u : ℝ} (hl : 1.28 ≤ l)
    (hh : 1 ≤ power10P (l-1.28)*u) :
    (1-u)*(power10P (l-1.28)+l*power10P' (l-1.28)) < l^2*power10P (l-1.28) := by
  let z := l-1.28
  have hz : 0 ≤ z := sub_nonneg.mpr hl
  obtain ⟨hp,hp'⟩ := power10_barrier_pos hz
  have hl' : 0 < l := by linarith only [hl]
  have hs : (power10P z-1)*(power10P z+(z+1.28)*power10P' z) <
      (z+1.28)^2 * (power10P z)^2 := by
    unfold power10P power10P'
    rw [← sub_pos,show (z+1.28)^2*(2.67+3.35*z+3*z^2+1.8*z^3)^2 -
        ((2.67+3.35*z+3*z^2+1.8*z^3)-1)*
          ((2.67+3.35*z+3*z^2+1.8*z^3)+(z+1.28)*(3.35+6*z+5.4*z^2)) =
        0.06012976+0.2354216*z+1.938812*z^2+15.3163408*z^3+40.069924*z^4+
        51.07872*z^5+41.056416*z^6+19.0944*z^7+3.24*z^8 by ring]
    positivity
  rw [show z+1.28 = l by dsimp [z];ring] at hs
  apply lt_of_mul_lt_mul_left _ hp.le
  have hn : 0 ≤ power10P z+l*power10P' z := by positivity
  change 1 ≤ power10P z*u at hh
  change power10P z * ((1-u)*(power10P z+l*power10P' z)) < power10P z * (l^2*power10P z)
  linarith only [hs,mul_le_mul_of_nonneg_right hh hn]

theorem power10_barrier {t : ℝ} (ht : 1 ≤ t) :
    power10P (millsL t-1.28)*(1-millsV t) < 1 := by
  let F := fun s => 1-power10P (millsL s-1.28)*(1-millsV s)
  have hd (s : ℝ) : HasDerivAt F
      (-(power10P' (millsL s-1.28)*millsV s*(1-millsV s) +
        power10P (millsL s-1.28)*(-(gaussianOmega s*millsQ s)))) s :=
    (((power10_pdiff _).comp s ((millsL_deriv s).sub_const 1.28)).mul
      ((millsV_deriv s).const_sub 1)).const_sub 1
  by_contra! hn
  obtain ⟨u,hu,hm⟩ := isCompact_Icc.exists_isMinOn (nonempty_Icc.mpr ht)
    (continuous_iff_continuousAt.mpr fun s => (hd s).continuousAt).continuousOn
  have hu' : F u ≤ 0 := (isMinOn_iff.mp hm t ⟨ht,le_rfl⟩).trans (sub_nonpos.mpr hn)
  have h1 : 1 < u := lt_of_le_of_ne hu.1 (by
    intro he
    rw [← he] at hu'
    exact not_lt_of_ge hu' (sub_pos.mpr power10_barrier_one))
  have hh := power10_barrier_alg (power10_l_one.trans (millsL_strict.monotone hu.1))
    (u := 1-millsV u) (sub_nonpos.mp hu')
  rw [sub_sub_cancel] at hh
  have ha := mul_lt_mul_of_pos_left hh (gaussianOmega_pos u)
  unfold millsV at ha
  obtain ⟨v,hv,hv'⟩ := left_decrease_witness (hd u) (by
    unfold millsQ millsV
    linarith only [ha]) h1
  exact not_le_of_gt hv' (isMinOn_iff.mp hm v ⟨hv.1,hv.2.trans hu.2⟩)

theorem power10_vlower {t : ℝ} (ht : 1 ≤ t) :
    (0.485-0.12*(millsL t-1.28))*millsL t ≤ millsV t := by
  let z := millsL t-1.28
  have hz : 0 ≤ z := sub_nonneg.mpr (power10_l_one.trans (millsL_strict.monotone ht))
  have hp := (power10_barrier_pos hz).1
  have hu : 1 ≤ (1-(0.485-0.12*z)*(z+1.28))*power10P z := by
    unfold power10P
    rw [← sub_nonneg,show (1-(0.485-0.12*z)*(z+1.28))*(2.67+3.35*z+3*z^2+1.8*z^3)-1 =
      0.012464+0.385482*z+0.34781*z^2+0.02502*z^3+0.00108*z^4+
        0.216*z^3*(z-0.55)^2 by ring]
    positivity
  rw [show z+1.28 = millsL t by dsimp [z];ring] at hu
  apply le_of_mul_le_mul_left _ hp
  change power10P z * ((0.485-0.12*z)*millsL t) ≤ power10P z * millsV t
  have h : power10P z * (1-millsV t) < 1 := power10_barrier ht
  linarith only [h,hu]

end Selection
