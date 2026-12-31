import Triad11Fifth

noncomputable section
open Real Set Filter
open scoped Topology
namespace Selection

variable {x t z d : ℝ}

def Triad11Growth (f : ℝ → ℝ) : Prop :=
  ∀ x t, |t-x| ≤ 1 → DifferentiableAt ℝ f t ∧ |deriv f t| ≤ 42 + 6*x^2

theorem triad11_growth (ht : |t-x| ≤ 1) : |t| ≤ |x| + 1 ∧ 5+2*|t| ≤ 42+6*x^2 := by
  have h := abs_add_le (t-x) x
  rw [sub_add_cancel] at h
  exact ⟨by linarith only [h,ht],by linarith only [h,ht,sq_nonneg (|x|-1),sq_abs x,sq_nonneg x]⟩

theorem triad11_growth5 : Triad11Growth (fun z => -deriv sharp10G z) := by
  intro x t ht
  have h := triad11_GD t
  refine ⟨h.neg.differentiableAt,?_⟩
  rw [h.neg.deriv,abs_neg]
  apply (abs_sub _ _).trans
  apply (add_le_add (abs_sub _ _) le_rfl).trans
  have h1 : |2*millsV t-1| ≤ 1 := by
    rw [abs_le]
    constructor <;> linarith only [millsV_pos t,millsV_lt_one t]
  have h2 : 0 < deriv (deriv gaussianOmega) t := gaussianOmega_second_pos t
  have h3 := (triad11_growth ht).1
  have h4 : millsL t + gaussianOmega t ≤ |x|+3 := by linarith only [h3,sharp10_sum t]
  have h5 : |deriv sharp10G t| ≤ 7+2*|x| := by linarith only [h3,triad11_GD_size t]
  rw [abs_mul,abs_mul,abs_mul,abs_mul,abs_of_pos (by norm_num : (0:ℝ)<6),
    abs_of_pos (by norm_num : (0:ℝ)<4),abs_of_pos (pow_pos h2 2),
    abs_of_pos (add_pos (millsL_pos t) (gaussianOmega_pos t))]
  linarith only [pow_le_pow_left₀ h2.le (gaussianOmega_second_lt_third t).le 2,
    mul_le_mul h1 (triad11_G_size t) (abs_nonneg _) (by norm_num),
    mul_le_mul h4 h5 (abs_nonneg _) (by positivity),
    sq_nonneg (8*|x|-13),sq_abs x]

theorem triad11_growth4 : Triad11Growth sharp10G :=
  fun _ t ht => ⟨(sharp10G_deriv t).differentiableAt,
    (triad11_GD_size t).trans (triad11_growth ht).2⟩

theorem triad11_growth3 : Triad11Growth (deriv (deriv gaussianOmega)) := by
  intro x t _
  have hd : HasDerivAt (deriv (deriv gaussianOmega)) (-sharp10G t) t := by
    rw [sharp10G_eq]
    convert gaussianOmega_third t using 1
    ring
  refine ⟨hd.differentiableAt,?_⟩
  rw [hd.deriv,abs_neg]
  linarith only [triad11_G_size t,sq_nonneg x]

theorem triad11_growth2 : Triad11Growth (fun z => -deriv gaussianOmega z) := by
  intro x t _
  have h := (gaussianOmega_second t).differentiableAt.hasDerivAt.neg
  refine ⟨h.differentiableAt,?_⟩
  rw [h.deriv,abs_neg,abs_of_pos (gaussianOmega_second_pos _)]
  linarith only [gaussianOmega_second_lt_third t,sq_nonneg x]

theorem triad11_growth1 : Triad11Growth gaussianOmega := by
  intro x t _
  refine ⟨(gaussianOmega_deriv t).differentiableAt,?_⟩
  rw [abs_of_neg (gaussianOmega_deriv_range t).2]
  linarith only [(gaussianOmega_deriv_range t).1,sq_nonneg x]

theorem triad11_growth0 : Triad11Growth normalLoss := by
  intro x t ht
  refine ⟨(normalLoss_deriv t).differentiableAt,?_⟩
  rw [(normalLoss_deriv t).deriv,abs_neg,abs_of_pos (gaussianOmega_pos _)]
  have h0 : gaussianOmega 0 ≤ 1 := by nlinarith only [short_omega_zero.2]
  linarith only [gaussianOmega_affine_bound t,h0,(triad11_growth ht).2,abs_nonneg t]

end Selection
