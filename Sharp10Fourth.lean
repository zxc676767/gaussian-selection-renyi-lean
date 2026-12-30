import Sharp10Slope
import Sharp10Density

/-! Fourth derivative estimates with one common envelope. -/
noncomputable section
open Real MeasureTheory Set Filter
open scoped Topology
namespace Selection
variable {n k : ℕ} {p v : Fin n → ℝ} {x y z κ β α : ℝ}

open ProbabilityTheory

def sharp10B := deriv sharp9P
def sharp10C := deriv sharp10B
def sharp10D := deriv sharp10C
def sharp10E := deriv sharp10D

theorem sharp10P_diff : Differentiable ℝ sharp9P :=
  gaussianJ_differentiable (nearUniform_law (by decide : 0 < 3)) 0

theorem sharp10B_diff : Differentiable ℝ sharp10B :=
  gaussianJ_twice (nearUniform_law (by decide : 0 < 3)) 0

theorem sharp10C_diff : Differentiable ℝ sharp10C :=
  gaussianJ_thrice (nearUniform_law (by decide : 0 < 3)) 0

theorem sharp10D_diff : Differentiable ℝ sharp10D := by
  unfold sharp10D sharp10C sharp10B
  rw [sharp9_derivative]
  exact fun t => (reg8_third sharp9D_kernel t).2.differentiableAt

theorem sharp10E_eval (y : ℝ) :
    Integrable (fun t => sharp9D t * sharp10G (t-y)) ∧
    sharp10E y = ∫ t, sharp9D t * sharp10G (t-y) := by
  unfold sharp10E sharp10D sharp10C sharp10B
  rw [sharp9_derivative]
  exact ⟨(reg8_third sharp9D_kernel y).1,(reg8_third sharp9D_kernel y).2.deriv⟩

theorem sharp10_integral_abs {F : ℝ → ℝ} (hi : Integrable F) {a : ℝ} (ha : 0 ≤ a)
    (h : ∀ t, |F t| ≤ sharp9D t * (6+t^2) * a) :
    |∫ t, F t| ≤ 9*a := by
  have hh := integral_mono hi.norm (sharp10D_major.1.mul_const a) (by
    intro t
    simp only [Real.norm_eq_abs]
    exact (h t).trans (mul_le_mul_of_nonneg_right (sharp10D_bound t) ha))
  rw [integral_mul_right,sharp10D_major.2] at hh
  rw [← Real.norm_eq_abs]
  exact (norm_integral_le_integral_norm _).trans hh

theorem sharp10E_size (hy : |y| ≤ 3) : |sharp10E y| ≤ 3 := by
  obtain ⟨hi,he⟩ := sharp10E_eval y
  rw [he,show (3:ℝ) = 9*(1/3) by norm_num]
  apply sharp10_integral_abs hi (by norm_num)
  intro t
  rw [abs_mul,abs_of_nonneg (sharp10D_nonneg t),mul_assoc]
  apply mul_le_mul_of_nonneg_left _ (sharp10D_nonneg t)
  linarith only [sharp10G_size (t-y),abs_sub t y,hy,sq_nonneg (2*|t|-1),sq_abs t]

theorem sharp10E_move (hy : |y| ≤ 1) : |sharp10E y - sharp10E 0| ≤ 9*|y| := by
  obtain ⟨hi,he⟩ := sharp10E_eval y
  obtain ⟨hj,hf⟩ := sharp10E_eval 0
  rw [he,hf,← integral_sub hi hj]
  apply sharp10_integral_abs (hi.sub' hj) (abs_nonneg _)
  intro t
  rw [sub_zero,← mul_sub,abs_mul,abs_of_nonneg (sharp10D_nonneg t),mul_assoc]
  exact mul_le_mul_of_nonneg_left (sharp10G_move hy t) (sharp10D_nonneg t)

theorem sharp10P_pos (t : ℝ) : 0 < sharp9P t :=
  gaussianJ_pos (nearUniform_law (by decide : 0 < 3)) 0 t

theorem sharp10B_pos (t : ℝ) : 0 < sharp10B t :=
  gaussianJ_deriv_pos (nearUniform_law (by decide : 0 < 3)) 0 t

theorem sharp10C_pos (t : ℝ) : 0 < sharp10C t :=
  gaussianJ_second_pos (nearUniform_law (by decide : 0 < 3)) 0 t

theorem sharp10D_pos (t : ℝ) : 0 < sharp10D t :=
  gaussianJ_third_pos (nearUniform_law (by decide : 0 < 3)) 0 t

theorem sharp10D_upper (t : ℝ) : sharp10D t < 1/3 :=
  gaussianJ_third_lt_third (nearUniform_law (by decide : 0 < 3)) 0 t

end Selection
