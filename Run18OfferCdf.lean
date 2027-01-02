import DualCdf

/-! Comparing maxima on different support faces in the same ambient space. -/
noncomputable section
open MeasureTheory ProbabilityTheory Real Set Filter
open scoped Topology
namespace Selection


variable {n m l : ℕ} {p q c v : Fin n → ℝ} {i j k : Fin n} {a h x y : ℝ}

theorem offer18_indicator (hp : Law p) (v : Fin n → ℝ) (t : ℝ) :
    Integrable (fun z => if supportMax hp v z < t then (1:ℝ) else 0) (gaussianSpace n) ∧
    (∫ z, (if supportMax hp v z < t then (1:ℝ) else 0) ∂gaussianSpace n) = gaussianK p v t := by
  have hm := measurableSet_lt (supportMax_meas hp v) (measurable_const (a := t))
  rw [show (fun z => if supportMax hp v z < t then (1:ℝ) else 0) =
    {z | supportMax hp v z < t}.indicator (fun _ => (1:ℝ)) by funext z; simp [indicator]]
  refine ⟨(integrable_const _).indicator hm,?_⟩
  rw [integral_indicator hm,setIntegral_const,smul_eq_mul,mul_one,supportMax_cdf hp]

theorem offer18_cdf (hp : Law p) (hq : Law q) (v c : Fin n → ℝ) (t : ℝ) :
    (∫ z, dualStep (supportMax hp v z) (supportMax hq c z) t ∂gaussianSpace n) =
      gaussianK p v t - gaussianK q c t := by
  obtain ⟨hi,he⟩ := offer18_indicator hp v t
  obtain ⟨hj,hf⟩ := offer18_indicator hq c t
  unfold dualStep
  rw [integral_sub hi hj,he,hf]

end Selection
