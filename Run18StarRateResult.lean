import Run18StarRateSum
import Run18StarRatePrice

/-! Explicit error in terms of a single atom probability. No optimal
prices or high-dimensional integrals occur on the right. -/
noncomputable section
open Set Real MeasureTheory ProbabilityTheory
namespace Selection

variable {n : ℕ} {p : Fin n → ℝ} {i j k : Fin n} {t L : ℝ}

theorem star18_rate [NeZero n] (hp : Law p) {z : ℝ} (hz : 0 < z)
    (hj : gaussianPhi z ≤ p j) :
    star18Cost p j - gaussianWidth p ∈ Icc 0 (star18Pairs p j * star18R (√2*z)) := by
  obtain ⟨c,hc,hlo,hhi⟩ := star18_sandwich hp ((gaussianPhi_pos z).trans_le hj)
  exact ⟨hlo,hhi.trans (star18_sum (by positivity : 0 < √2*z)
    (fun _ hi => star18_price hp hc hi hj))⟩

theorem star18_rate_gap [NeZero n] (hp : Law p) (hl : 0 < L)
    (hj : gaussianPhi (L/√2) ≤ p j) :
    star18Cost p j - gaussianWidth p ∈ Icc 0 (star18Pairs p j * star18R L) := by
  simpa only [mul_div_cancel₀ L (show √(2:ℝ) ≠ 0 by positivity)] using
    star18_rate hp (show 0 < L/√2 by positivity) hj

theorem star18_rate_dimension [NeZero n] (hp : Law p) (hl : 0 < L)
    (hj : gaussianPhi (L/√2) ≤ p j) :
    star18Cost p j - gaussianWidth p ∈ Icc 0 ((n:ℝ)^2 * star18R L) := by
  obtain ⟨h1,h2⟩ := star18_rate_gap hp hl hj
  refine ⟨h1,h2.trans (mul_le_mul_of_nonneg_right ?_ ?_)⟩
  · have h := Finset.card_le_univ (star18Set p j)
    rw [Fintype.card_fin] at h
    unfold star18Pairs
    rw [sq]
    exact mul_le_mul (by exact_mod_cast h)
      (by exact_mod_cast (Nat.sub_le (star18Set p j).card 1).trans h)
      (by positivity) (by positivity)
  unfold star18R
  positivity

end Selection
