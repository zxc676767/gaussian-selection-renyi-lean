import Lift15Box
import Phase15Integral
import Lift15Param

noncomputable section
open MeasureTheory ProbabilityTheory
namespace Selection

def lift15Kernel (q r s a b t : ℝ) (z : ℂ) :=
  phase15Density q t z * (gauss15Φ (lift15Arg r a z t)*gauss15Φ (lift15Arg s b z t))

def lift15Bound (q r s R t : ℝ) := lift15Major (|q| * R) t *
  (Real.exp ((|r| * R)^2/2)*Real.exp ((|s| * R)^2/2))

theorem lift15_bound_int (q r s R : ℝ) : Integrable (lift15Bound q r s R) :=
  (lift15_major_int _).mul_const _

theorem lift15_density (q t : ℝ) {z : ℂ} {R : ℝ} (hz : ‖z‖ ≤ R) :
    ‖phase15Density q t z‖ ≤ lift15Major (|q| * R) t := by
  have h : |q*z.re| ≤ |q| * R := by
    rw [abs_mul]
    exact mul_le_mul_of_nonneg_left ((Complex.abs_re_le_abs z).trans hz) (abs_nonneg _)
  rw [phase15Density,phase15W,norm_mul,Complex.norm_real,Real.norm_eq_abs,
    abs_of_nonneg (gaussianPDFReal_nonneg _ _ _),gauss15_norm_exp,Complex.mul_re,
    Complex.ofReal_re,Complex.ofReal_im,zero_mul,sub_zero,mul_comm q t,mul_assoc]
  exact lift15_major _ _ _ h

theorem lift15_bound (q r s a b : ℝ) {z : ℂ} {R : ℝ} (hz : ‖z‖ ≤ R) (t : ℝ) :
    ‖lift15Kernel q r s a b t z‖ ≤ lift15Bound q r s R t := by
  rw [lift15Kernel,norm_mul,norm_mul]
  have hd := lift15_density q t hz
  exact mul_le_mul hd (mul_le_mul (lift15_cdf r a t hz) (lift15_cdf s b t hz)
    (norm_nonneg _) (Real.exp_pos _).le)
    (mul_nonneg (norm_nonneg _) (norm_nonneg _)) ((norm_nonneg _).trans hd)

theorem lift15_cont (q r s a b : ℝ) (z : ℂ) :
    Continuous (fun t => lift15Kernel q r s a b t z) := by
  have ha : Continuous (fun t => gauss15Φ (lift15Arg r a z t)) :=
    gauss15_cdf_cont.comp (show Continuous (lift15Arg r a z) by unfold lift15Arg; fun_prop)
  have hb : Continuous (fun t => gauss15Φ (lift15Arg s b z t)) :=
    gauss15_cdf_cont.comp (show Continuous (lift15Arg s b z) by unfold lift15Arg; fun_prop)
  refine Continuous.mul ?_ (ha.mul hb)
  simp only [phase15Density,phase15W,scoreNormal_identity]
  fun_prop

theorem lift15_int (q r s a b : ℝ) (z : ℂ) :
    Integrable (fun t => lift15Kernel q r s a b t z) :=
  (lift15_bound_int q r s ‖z‖).mono' (lift15_cont q r s a b z).aestronglyMeasurable
    (ae_of_all _ (lift15_bound q r s a b le_rfl))

theorem lift15_hd (q r s a b t : ℝ) :
    Differentiable ℂ (lift15Kernel q r s a b t) := by
  have hd : Differentiable ℂ gauss15Φ := fun z => (gauss15_cdf z).differentiableAt
  have hv (u c : ℝ) : Differentiable ℂ (fun z => gauss15Φ (lift15Arg u c z t)) :=
    hd.comp (show Differentiable ℂ (fun z => lift15Arg u c z t) by unfold lift15Arg; fun_prop)
  have hf : Differentiable ℂ (phase15Density q t) := by
    unfold phase15Density phase15W
    fun_prop
  exact hf.mul ((hv r a).mul (hv s b))

def lift15J (q r s a b : ℝ) (z : ℂ) := ∫ t, lift15Kernel q r s a b t z

theorem lift15_entire (q r s a b : ℝ) : Differentiable ℂ (lift15J q r s a b) :=
  lift15_param (lift15_cont q r s a b) (lift15_hd q r s a b)
    (fun R => ⟨_,lift15_bound_int q r s R,fun _ hz => lift15_bound q r s a b hz⟩)

end Selection