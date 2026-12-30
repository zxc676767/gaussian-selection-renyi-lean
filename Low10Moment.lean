import Gap8Value
import Reg8Third
import Cap10Core

noncomputable section
open Set Real MeasureTheory ProbabilityTheory Filter
open scoped Topology
namespace Selection

variable {n : ℕ} {p : Fin n → ℝ}

theorem low10_r : wr9R = reg8R := by
  ext t
  rw [wr9R,div_eq_iff (millsL_pos t).ne']
  unfold wr9_r reg8R millsQ millsV
  ring

theorem low10_third (hp : Law p) (v : Fin n → ℝ) (x : ℝ) :
    (∫ t, nearDensity p v x t * wr9R t) =
      deriv (deriv (gaussianM p v)) x - 3 * gaussianM p v x * deriv (gaussianM p v) x +
        (gaussianM p v x)^3 := by
  obtain ⟨hi,hd⟩ := reg8_third (nearKernel hp v) (-x)
  rw [low10_r,(near_integral (f := reg8R) hp v x hi).2,gaussianM_second_formula hp]
  have he : deriv (deriv (deriv (gaussianJ p v))) (-x) =
      ∫ t, gaussianK p v t * (gaussianOmega (t- -x) * reg8R (t- -x)) := hd.deriv
  rw [he]
  ring

theorem low10_equation (hp : Law p) (v : Fin n → ℝ) (x : ℝ) {q : ℝ → ℝ}
    (he : osc9Density x q = nearDensity p v x) :
    gaussianM p v x * cap10D x q =
      gaussianM p v x * deriv (deriv (gaussianM p v)) x - 2*(deriv (gaussianM p v) x)^2 := by
  have hm : cap10M x q = gaussianM p v x := by
    rw [cap10M,cap10Int,he,(near_first hp v x).2]
  rw [cap10D,hm,cap10Int,cap10Int,he,(gap8_value_quad hp v x).2,low10_third hp v x]
  have h := (gaussianM_pos hp v x).ne'
  unfold osc9D
  field_simp
  ring

end Selection
