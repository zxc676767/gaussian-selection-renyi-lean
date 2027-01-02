import Run18RegimeBase
import Run18ShannonTail

/-! The relative error vanishes as the lower input endpoint diverges. -/
noncomputable section
open Real Set Filter
open scoped Topology
namespace Selection


variable {ι : Type*} {F : Filter ι} {b f g : ι → ℝ} {z : ℝ} {n : ℕ}

theorem horizon18_bound {k : ℝ} (hk : 10 ≤ k) :
    log (regime18J k) ≤ log (3*√(2*π))+log k := by
  have hp : 0 < k := by linarith only [hk]
  have hs : √k ≤ k := sqrt_le_iff.mpr ⟨hp.le, by nlinarith only [hk]⟩
  rw [← log_mul (by positivity) hp.ne']
  unfold regime18J
  apply log_le_log (by positivity)
  have ht := mul_le_mul_of_nonneg_left (show 1+2*√k ≤ 3*k by linarith only [hs,hk])
    (show 0 ≤ √(2*π) by positivity)
  exact ht.trans_eq (by ring)

theorem horizon18_error (n : ℕ) : Tendsto (regime18E n) atTop (𝓝 0) := by
  have ht : Tendsto (fun k : ℝ => log (3*√(2*π))/k) atTop (𝓝 0) :=
    tendsto_const_nhds.div_atTop tendsto_id
  have he := (ht.add shannon18_log).const_mul (n:ℝ)
  rw [zero_add,mul_zero] at he
  refine tendsto_of_tendsto_of_tendsto_of_le_of_le' tendsto_const_nhds he ?_ ?_
  · filter_upwards [eventually_ge_atTop (10:ℝ)] with k hk
    exact div_nonneg (mul_nonneg (Nat.cast_nonneg _) (zero_le_one.trans (regime18_base hk)))
      (show 0 ≤ k by linarith only [hk])
  filter_upwards [eventually_ge_atTop (10:ℝ)] with k hk
  rw [regime18E,mul_div_assoc,← add_div]
  exact mul_le_mul_of_nonneg_left (div_le_div_of_nonneg_right
    (horizon18_bound hk) (by linarith only [hk])) (Nat.cast_nonneg _)

end Selection
