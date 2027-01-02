import Run18StarRateResult

/-! One exponential weight dominates a simultaneous exceedance, with exact Gaussian integral. -/
noncomputable section
open Real Set Filter MeasureTheory ProbabilityTheory
open scoped Topology
namespace Selection

variable {n : ℕ} {p c : Fin n → ℝ} {i j k : Fin n} {L t z x s : ℝ}

def thinprice18W (j i k : Fin n) (L : ℝ) (v : Fin n → ℝ) :=
  exp (-2*(L/3)*L) * star18Triple j i k (L/3) v

theorem thinprice18_nonneg (j i k : Fin n) (L : ℝ) (v : Fin n → ℝ) :
    0 ≤ thinprice18W j i k L v := by
  unfold thinprice18W star18Triple
  positivity

theorem thinprice18_one (hL : 0 ≤ L) {v : Fin n → ℝ} (hi : L ≤ v i - v j)
    (hk : L ≤ v k - v j) : 1 ≤ thinprice18W j i k L v := by
  rw [thinprice18W,star18Triple,←exp_add,one_le_exp_iff]
  have hh := mul_nonneg (show 0 ≤ L/3 by positivity)
    (show 0 ≤ v i + v k - 2*v j - 2*L by linarith only [hi,hk])
  linarith only [hh]

theorem thinprice18_integral (hi : i ≠ j) (hk : k ≠ j) (h : i ≠ k) (L : ℝ) :
    Integrable (thinprice18W j i k L) (gaussianSpace n) ∧
    (∫ v, thinprice18W j i k L v ∂gaussianSpace n) = exp (-(L^2)/3) := by
  obtain ⟨hm,he⟩ := star18_mgf hi hk h (L/3)
  refine ⟨hm.const_mul _,?_⟩
  unfold thinprice18W
  rw [integral_mul_left,he,← exp_add]
  congr 1
  ring

end Selection
