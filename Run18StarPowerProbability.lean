import Run18StarPowerMills
import Run18StarPowerCube

/-! Remove the inverse normal cdf and all prices. The parameter x
may be any sufficiently small upper bound for the tail mass. -/
noncomputable section
open Real Set Filter MeasureTheory ProbabilityTheory
open scoped Topology
namespace Selection

variable {n : ℕ} {p : Fin n → ℝ} {j : Fin n} {x z : ℝ}

theorem star18_power_six (hz : 1 ≤ z) (hx : gaussianPhi (-z) = x)
    (hl : z^2 ≤ 2 * (-log x)) :
    star18R (√2*z)^6 ≤ 52488 * x^8 * (-log x) := by
  have hp : 0 < z := zero_lt_one.trans_le hz
  have hu := (star18_mills hz).2
  rw [hx] at hu
  have he := star18_cube hp hu
  have h0 : 0 ≤ star18R (√2*z) := by unfold star18R; positivity
  calc
    _ = (star18R (√2*z)^3)^2 := by ring
    _ ≤ (162*z*x^4)^2 := pow_le_pow_left₀ (by positivity) he _
    _ = (26244*x^8)*z^2 := by ring
    _ ≤ (26244*x^8)*(2*(-log x)) := mul_le_mul_of_nonneg_left hl (by positivity)
    _ = _ := by ring

theorem star18_probability [NeZero n] (hp : Law p) (hx : 0 < x)
    (hu : x ≤ gaussianPhi (-1)) (hj : 1-p j ≤ x) {r : ℝ} (hr : star18Pairs p j ≤ r) :
    (star18Cost p j - gaussianWidth p)^6 ≤ 52488 * r^6 * x^8 * (-log x) := by
  obtain ⟨z,hz,he,hl⟩ := star18_quantile hx hu
  have hz' : 0 < z := zero_lt_one.trans_le hz
  have hj' : gaussianPhi z ≤ p j := by linarith only [triad_phi_add_neg z,he,hj]
  obtain ⟨h1,h2⟩ := star18_rate hp hz' hj'
  have hs : 0 ≤ star18R (√2*z) := by unfold star18R; positivity
  have h3 := h2.trans (mul_le_mul_of_nonneg_right hr hs)
  refine (pow_le_pow_left₀ h1 h3 6).trans ?_
  rw [mul_pow]
  exact (mul_le_mul_of_nonneg_left (star18_power_six hz he hl)
    (show 0 ≤ r^6 by positivity)).trans_eq (by ring)

theorem star18_dim [NeZero n] (hp : Law p) (hx : 0 < x)
    (hu : x ≤ gaussianPhi (-1)) (hj : 1-p j ≤ x) :
    (star18Cost p j - gaussianWidth p)^6 ≤ 52488 * (n:ℝ)^12 * x^8 * (-log x) := by
  have h := Finset.card_le_univ (star18Set p j)
  rw [Fintype.card_fin] at h
  have hr : star18Pairs p j ≤ (n:ℝ)^2 := by
    unfold star18Pairs
    rw [sq]
    exact mul_le_mul (by exact_mod_cast h)
      (by exact_mod_cast (Nat.sub_le (star18Set p j).card 1).trans h)
      (by positivity) (by positivity)
  simpa only [←pow_mul] using star18_probability hp hx hu hj hr

end Selection
