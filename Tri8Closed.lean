import Tri8Weight

/-! Gaussian edge evaluation and the exact formula on the two axes. -/
noncomputable section
open Real Set ProbabilityTheory MeasureTheory Filter
namespace Selection

theorem tri8_gaussian_coefficient :
    scoreNormalConst*(2/√6)/(2*√π) = 1/(2*π*√3) := by
  have h : √(2*π)*√6*√π = 2*π*√3 := by
    rw [← sqrt_mul (by positivity),← sqrt_mul (by positivity),
      show 2*π*6*π = (2*π)^2*3 by ring,sqrt_mul (sq_nonneg _),sqrt_sq (by positivity)]
  rw [sqrt_mul (show (0:ℝ) ≤ 2 by norm_num)] at h
  unfold scoreNormalConst
  field_simp
  linarith only [h]

theorem tri8_phi_gaussian (b : ℝ) :
    HasDerivAt (fun z => gaussianPhi ((2*z)/√6)/(2*√π))
      (exp (-(b^2)/3)*(1/(2*π*√3))) b := by
  have hd : HasDerivAt (fun z => 2*z/√6) (2/√6) b := by
    simpa only [mul_one] using ((hasDerivAt_id' b).const_mul 2).div_const (√6)
  have hg := ((gaussianPhi_deriv (2*b/√6)).comp b hd).div_const (2*√π)
  have hh : -((2*b/√6)^2)/2 = -(b^2)/3 := by
    rw [div_pow,sq_sqrt (by norm_num)]
    ring
  rw [scoreNormal_identity,hh] at hg
  convert hg using 1
  rw [← tri8_gaussian_coefficient]
  ring

theorem tri8_center_eval (b : ℝ) :
    tri8Center b = gaussianPhi ((2*b)/√6)/(2*√π) := by
  let f (z : ℝ) := tri8Center z - gaussianPhi ((2*z)/√6)/(2*√π)
  have hd (z : ℝ) : HasDerivAt f 0 z := by
    simpa only [sub_self] using (tri8_centred_deriv z).sub (tri8_phi_gaussian z)
  have hc (x y : ℝ) (hxy : x ≤ y) : f x = f y := by
    rcases hxy.eq_or_lt with h|h
    · rw [h]
    obtain ⟨_,_,he⟩ := exists_hasDerivAt_eq_slope f (fun _ => 0) h
      (fun z _ => (hd z).continuousAt.continuousWithinAt) (fun z _ => hd z)
    have hh := (div_eq_iff (sub_pos.mpr h).ne').mp he.symm
    exact (sub_eq_zero.mp (hh.trans (zero_mul _))).symm
  have he : f b = f 0 := (le_total b 0).elim (hc b 0) (fun h => (hc 0 b h).symm)
  have hz : tri8Center 0 = 1/(4*√π) := by
    simpa only [tri8Center,add_zero] using triad_integral_sq_Phi
  unfold f at he
  rw [hz,mul_zero,zero_div,SharpGap.phi_zero] at he
  exact sub_eq_zero.mp (he.trans (by ring))

theorem tri8_edge_product (a t : ℝ) :
    gaussianPDFReal 0 1 t * gaussianPDFReal 0 1 (t+a) =
      exp (-(a^2)/4)*(gaussianPDFReal 0 1 (t+a/2))^2 := by
  simp only [scoreNormal_identity,mul_pow]
  rw [← exp_nat_mul,mul_mul_mul_comm,← exp_add,mul_left_comm (exp _),← exp_add]
  norm_num
  ring_nf

theorem tri8_edge_eval (a b : ℝ) :
    (∫ t, gaussianPDFReal 0 1 t*gaussianPDFReal 0 1 (t+a)*gaussianPhi (t+b)) =
      tri8Weight a b := by
  have he (t : ℝ) :
      gaussianPDFReal 0 1 t*gaussianPDFReal 0 1 (t+a)*gaussianPhi (t+b) =
      exp (-(a^2)/4)*((gaussianPDFReal 0 1 (t+a/2))^2*gaussianPhi (t+a/2+(b-a/2))) := by
    rw [tri8_edge_product,show t+a/2+(b-a/2) = t+b by ring,mul_assoc]
  simp only [he]
  rw [integral_mul_left,integral_add_right_eq_self
    (fun t => (gaussianPDFReal 0 1 t)^2*gaussianPhi (t+(b-a/2))) (a/2)]
  change exp (-(a^2)/4)*tri8Center (b-a/2) = _
  rw [tri8_center_eval,show 2*(b-a/2) = 2*b-a by ring]
  rfl

theorem tri8_split_eval (d : ℝ) :
    tri8Split d = 2*tri8Weight 0 d + tri8Weight d 0 := by
  have h1 := (tri8_phi_mul triad_pdf_sq_integrable d).const_mul (2:ℝ)
  have h2 := tri8_edge_integrable d 0
  simp only [add_zero] at h2
  unfold tri8Split
  simp only [mul_assoc (2:ℝ)]
  rw [integral_add h1 h2,integral_mul_left,← tri8_edge_eval,← tri8_edge_eval]
  simp only [add_zero,sq]

end Selection

