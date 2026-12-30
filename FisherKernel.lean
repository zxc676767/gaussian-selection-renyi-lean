import FisherWeight
import FisherIntegral
import FisherEnd

/-! A translated Gaussian product with a quadratic exponential weight. -/
noncomputable section
open Real MeasureTheory Set
namespace Selection
variable {n : ℕ} {p v : Fin n → ℝ} {i : Fin n}

def fisherKernel (p v : Fin n → ℝ) (a x m t u : ℝ) :=
  exp ((1-a)*(u-x)^2/2-m*(u-x)) *
    (gaussianK p v (t+a*(u-x)) * gaussianOmega (t+a*(u-x)-u))

theorem fisher_kernel_integrable (hp : Law p) (v : Fin n → ℝ) (a x m u : ℝ) :
    Integrable fun t => fisherKernel p v a x m t u :=
  ((gaussianJ_kernel_integrable hp v u).comp_add_right (a*(u-x))).const_mul _

theorem fisher_kernel_integral (p v : Fin n → ℝ) (a x m u : ℝ) :
    (∫ t, fisherKernel p v a x m t u) =
      exp ((1-a)*(u-x)^2/2-m*(u-x)) * gaussianJ p v u := by
  unfold fisherKernel gaussianJ
  rw [integral_mul_left, integral_add_right_eq_self
    (fun t => gaussianK p v t * gaussianOmega (t-u)) (a*(u-x))]

theorem fisher_kernel_pos (p v : Fin n → ℝ) (a x m t u : ℝ) :
    0 < fisherKernel p v a x m t u :=
  mul_pos (exp_pos _) (gaussianJ_kernel_pos p v u _)

theorem fisher_kernel_deriv (p v : Fin n → ℝ) (a x m t u : ℝ) :
    HasDerivAt (fisherKernel p v a x m t)
      (fisherKernel p v a x m t u * fisherScore p v a x m t u) u := by
  have hd := (hasDerivAt_id' u).sub_const x
  have hq : HasDerivAt (fun z => (z-x)^2/2) (u-x) u := by
    convert (hd.pow 2).div_const (2:ℝ) using 1
    norm_num
  have he : HasDerivAt (fun z => (1-a)*(z-x)^2/2 - m*(z-x)) ((1-a)*(u-x)-m) u := by
    simpa only [← mul_div_assoc,mul_one] using
      (hq.const_mul (1-a)).sub (hd.const_mul m)
  have hz := (hd.const_mul a).const_add t
  have hk := (fisher_K_deriv p v (t+a*(u-x))).comp u hz
  have hw := (gaussianOmega_deriv _).comp u (hz.sub (hasDerivAt_id' u))
  have h := he.exp.mul (hk.mul hw)
  simp only [Function.comp_def,mul_one] at h
  convert h using 1
  unfold fisherKernel fisherScore millsL
  ring

theorem fisher_compensation (hp : Law p) (hi : 0 < p i) {x a : ℝ} (hx : v i ≤ x)
    (ha : 0 < a) (hb : a ≤ 1/2) (hN : a * (positiveSupport p).card = 1) (m : ℝ) :
    ∃ A : ℝ, 0 < A ∧ ConvexOn ℝ (Ici x) (fun u =>
      exp ((1-a)*(u-x)^2/2-m*(u-x)) * gaussianJ p v u - (u-x)^2/2 * A) := by
  obtain ⟨R,hR⟩ := fisher_score_tail p v x m ha hb
  have hc (t b : ℝ) (hb' : b = 0 ∨ (b = fisherKernel p v a x m t x ∧ R ≤ t)) :
      ConvexOn ℝ (Ici x) (fun u => fisherKernel p v a x m t u - (u-x)^2/2 * b) := by
    apply fisher_convex (fisher_kernel_pos p v a x m t) (fisher_kernel_deriv p v a x m t)
      (fisher_score_rising hi hx ha hb hN m t)
    exact hb'.imp_right (fun h => ⟨h.1,hR t h.2⟩)
  simpa only [fisher_kernel_integral] using
    (fisher_integral (F := fisherKernel p v a x m) (fisher_kernel_integrable hp v a x m)
      (fun t => fisher_kernel_pos p v a x m t x) hc)

end Selection
