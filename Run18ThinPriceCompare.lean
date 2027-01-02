import Run18ThinPriceIndicator
import Run18ThinPriceSum

/-! A comparison with a binary event that uses the mass of a single follower and an explicit correction. -/
noncomputable section
open Real Set Filter MeasureTheory ProbabilityTheory
open scoped Topology
namespace Selection

variable {n : ℕ} {p c : Fin n → ℝ} {i j k : Fin n} {L t z x s : ℝ}

theorem thinprice18_compare [NeZero n] (hp : Law p) (hi : i ∈ star18Set p j)
    (hL : 0 ≤ L) (hg : c j - c i ≤ L) (hc : ∀ k ∈ star18Set p j, c k ≤ c i)
    (hm : pickMass (gaussianSpace n) (rule p (fun i v => v i) c) = p) :
    (gaussianSpace n {v | v j - v i < -L}).toReal ≤
      p i + (((star18Set p j).card - 1 : ℕ) : ℝ) * exp (-(L^2)/3) := by
  have he : MeasurableSet {v : Fin n → ℝ | v j - v i < -L} :=
    measurableSet_lt ((measurable_pi_apply j).sub (measurable_pi_apply i)) measurable_const
  have hf := pickFiber (rule_measurable (Z:=fun l (v : Fin n → ℝ) => v l)
    (fun l => measurable_pi_apply l) p c) i
  obtain ⟨ha,hs⟩ := thinprice18_sum hi L
  have hi1 := (integrable_const (μ:=gaussianSpace n) (1:ℝ)).indicator he
  have hi2 := (integrable_const (μ:=gaussianSpace n) (1:ℝ)).indicator hf
  have h := integral_mono_ae hi1 (hi2.add ha) (thinprice18_indicator hp hi hL hg hc)
  simp only [Pi.add_apply] at h
  rw [integral_add hi2 ha,hs,integral_indicator_const _ he,integral_indicator_const _ hf,
    smul_eq_mul,smul_eq_mul,mul_one,mul_one] at h
  rw [← congrFun hm i]
  exact h

end Selection
