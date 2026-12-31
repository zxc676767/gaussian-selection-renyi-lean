import Inter11Cone
import StrongShortDensity
import LongTangent

noncomputable section
open Set Real MeasureTheory ProbabilityTheory Filter
open scoped Topology
namespace Selection

theorem cone11_shift (x : ℝ) {a s : ℝ} (ha : 0 < a) (hs : s ≤ a)
    (ho : a ≤ gaussianOmega (-s)) :
    gaussianPhi x ≤ 0.4/a*exp (a*x+a^2/2-(a-s)^2/2) := by
  have mp (t : ℝ) (ht : -s ≤ t) :
      gaussianPDFReal 0 1 t ≤ 0.4*exp (a*t+a^2/2-(a-s)^2/2) := by
    rw [strong_pdf_id]
    apply mul_le_mul (by linarith only [strong_omega_zero.2]) _ (exp_pos _).le (by norm_num)
    apply exp_le_exp.mpr
    linarith only [pow_le_pow_left₀ (sub_nonneg.mpr hs)
      (show a-s ≤ t+a by linarith only [ht]) 2]
  have h0 : gaussianPhi (-s) ≤ 0.4/a*exp (a*(-s)+a^2/2-(a-s)^2/2) := by
    have h := mul_le_mul_of_nonneg_left ho (gaussianPhi_pos (-s)).le
    rw [gaussianPhi_mul_omega] at h
    rw [div_mul_eq_mul_div,le_div_iff₀ ha]
    exact h.trans (mp _ le_rfl)
  rcases le_total x (-s) with hh|hh
  · let f := fun t => gaussianPhi t*exp (-(a*t))
    have hd (t : ℝ) : HasDerivAt f
        ((gaussianPDFReal 0 1 t - gaussianPhi t*a)*exp (-(a*t))) t := by
      convert (gaussianPhi_deriv t).mul (((hasDerivAt_id' t).const_mul a).neg.exp) using 1
      ring
    have hm : MonotoneOn f (Iic (-s)) := by
      apply monotoneOn_of_deriv_nonneg (convex_Iic _)
        (fun t _ => (hd t).continuousAt.continuousWithinAt)
        (fun t _ => (hd t).differentiableAt.differentiableWithinAt)
      intro t ht
      rw [(hd t).deriv]
      refine mul_nonneg (sub_nonneg.mpr ?_) (exp_pos _).le
      have h := mul_le_mul_of_nonneg_left
        (ho.trans (gaussianOmega_strictAnti.antitone (mem_Iic.mp (interior_subset ht))))
        (gaussianPhi_pos t).le
      rwa [gaussianPhi_mul_omega] at h
    apply le_of_mul_le_mul_right _ (exp_pos (-(a*x)))
    refine (hm hh (mem_Iic.mpr le_rfl) hh).trans ((mul_le_mul_of_nonneg_right h0 (exp_pos _).le).trans ?_)
    rw [mul_assoc,←exp_add,mul_assoc,←exp_add]
    apply le_of_eq
    congr 2
    ring
  let f := fun t => 0.4/a*exp (a*t+a^2/2-(a-s)^2/2)-gaussianPhi t
  have hd (t : ℝ) : HasDerivAt f
      (0.4*exp (a*t+a^2/2-(a-s)^2/2)-gaussianPDFReal 0 1 t) t := by
    convert ((((((hasDerivAt_id' t).const_mul a).add_const (a^2/2)).sub_const
      ((a-s)^2/2)).exp).const_mul (0.4/a)).sub (gaussianPhi_deriv t) using 1
    field_simp
    ring
  have hm : MonotoneOn f (Ici (-s)) := by
    apply monotoneOn_of_deriv_nonneg (convex_Ici _)
      (fun t _ => (hd t).continuousAt.continuousWithinAt)
      (fun t _ => (hd t).differentiableAt.differentiableWithinAt)
    intro t ht
    rw [(hd t).deriv]
    exact sub_nonneg.mpr (mp _ (mem_Ici.mp (interior_subset ht)))
  exact sub_nonneg.mp ((sub_nonneg.mpr h0).trans (hm (mem_Ici.mpr le_rfl) hh hh))

theorem cone11_omega : 1.5*√2 ≤ gaussianOmega (-1.76) := by
  have h := long_omega_tangent (-1) (-1.76)
  rw [(gaussianOmega_deriv _).deriv] at h
  have hk := strong_omega_neg_one
  have hs : √2 ≤ 1.415 := (sqrt_le_iff.mpr ⟨by norm_num,by norm_num⟩)
  linarith only [hs,h,hk,pow_le_pow_left₀ (by norm_num) hk.le 2]

end Selection
