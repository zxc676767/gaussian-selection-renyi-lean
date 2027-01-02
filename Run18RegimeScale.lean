import Run18RegimeBase
import Run18LowBandLoss

/-! A log-loss bound uniform over all log odds above the input floor. -/
noncomputable section
open Real Set Filter
open scoped Topology
namespace Selection


variable {n m l : ℕ} {p v : Fin n → ℝ} {i j : Fin n} {K E k u a h x : ℝ}

theorem regime18_sqrt (hK : 0 < K) (hk : K ≤ k) :
    √(2*k) ≤ k/K * (2*√K) := by
  have hp := hK.trans_le hk
  have ht : 1 ≤ k/K := (one_le_div hK).mpr hk
  have he : 2*k ≤ (k/K * (2*√K))^2 := by
    rw [mul_pow,mul_pow,sq_sqrt hK.le]
    have hh := mul_le_mul_of_nonneg_left ht hp.le
    have h1 : (k/K)^2*(2^2*K) = 4*(k*(k/K)) := by field_simp; ring
    rw [h1]
    linarith only [hh,hp]
  exact (sqrt_le_iff.mpr ⟨by positivity,he⟩)

theorem regime18_scale (hK : 10 ≤ K) (hk : K ≤ k) :
    log (√(2*π)*(1+√(2*k))) ≤ k/K*log (regime18J K) := by
  have hp : 0 < K := by linarith only [hK]
  have hq := hp.trans_le hk
  have ht : 1 ≤ k/K := (one_le_div hp).mpr hk
  have hu := mul_le_mul_of_nonneg_left (add_le_add ht (regime18_sqrt hp hk))
    (show 0 ≤ √(2*π) by positivity)
  have he : √(2*π)*(k/K+k/K*(2*√K)) = k/K*regime18J K := by
    unfold regime18J
    ring
  rw [he] at hu
  have h1 := log_le_log (by positivity) hu
  rw [log_mul (x:=k/K) (by positivity) (by unfold regime18J;positivity)] at h1
  have h2 := mul_le_mul_of_nonneg_left (regime18_base hK) (sub_nonneg.mpr ht)
  linarith only [h1,h2,Real.log_le_sub_one_of_pos (div_pos hq hp)]

end Selection
