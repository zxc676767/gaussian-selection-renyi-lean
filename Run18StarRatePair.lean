import Run18StarRatePositive
import Run18StarRateTriple

/-! A finite-threshold bound on the expected overlap of two gains. -/
noncomputable section
open Set Real MeasureTheory ProbabilityTheory
namespace Selection

variable {n : ℕ} {p : Fin n → ℝ} {i j k : Fin n} {t L : ℝ}

def star18R (L : ℝ) := exp (-1 - L^2/3) / (2*(L/3))

theorem star18_pair_int (j i k : Fin n) (c : Fin n → ℝ) :
    Integrable (fun x => min (star18Gap j i c x) (star18Gap j k c x)) (gaussianSpace n) :=
  (star18_gap_int j i c).inf (star18_gap_int j k c)

theorem star18_pair_tilt (ht : 0 < t) (hi : i ≠ j) (hk : k ≠ j) (h : i ≠ k)
    {c : Fin n → ℝ} (h1 : L ≤ c j - c i) (h2 : L ≤ c j - c k) :
    (2*t) * (∫ x, min (star18Gap j i c x) (star18Gap j k c x) ∂gaussianSpace n) ≤
      exp (-1 - 2*t*L + 3*t^2) := by
  obtain ⟨ha,he⟩ := star18_mgf hi hk h t
  rw [exp_add,←he,←integral_mul_left,←integral_mul_left]
  exact integral_mono ((star18_pair_int j i k c).const_mul _) (ha.const_mul _)
    (star18_excess_price ht h1 h2)

theorem star18_pair (hl : 0 < L) (hi : i ≠ j) (hk : k ≠ j) (h : i ≠ k)
    {c : Fin n → ℝ} (h1 : L ≤ c j - c i) (h2 : L ≤ c j - c k) :
    (∫ x, min (star18Gap j i c x) (star18Gap j k c x) ∂gaussianSpace n) ≤
      star18R L := by
  unfold star18R
  apply (le_div_iff₀' (by positivity : 0 < 2*(L/3))).mpr
  have hv := star18_pair_tilt (show 0 < L/3 by positivity) hi hk h h1 h2
  rwa [show -1 - 2*(L/3)*L + 3*(L/3)^2 = -1-L^2/3 by ring] at hv

end Selection
