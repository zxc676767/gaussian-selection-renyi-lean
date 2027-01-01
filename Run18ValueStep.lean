import Run18ValueScale
import Run18BarrierDirect

/-! Control of the shift from m to m+1 competitors. -/
noncomputable section
open Real
namespace Selection

theorem value18_step {m : ℕ} (hm : 1 < m) :
    0 ≤ barrier18K (m+1) - barrier18K m ∧
    barrier18K m * (barrier18K (m+1) - barrier18K m) ≤ 2/(m:ℝ) := by
  have hx : 0 < (m:ℝ) := by positivity
  have he : barrier18K m ≤ barrier18K (m+1) := sqrt_le_sqrt
    (mul_le_mul_of_nonneg_left (log_le_log hx (by exact_mod_cast Nat.le_succ m))
      (by norm_num))
  refine ⟨sub_nonneg.mpr he,?_⟩
  have hg := log_le_sub_one_of_pos (show 0 < ((m+1 : ℕ):ℝ)/(m:ℝ) by positivity)
  rw [log_div (by positivity) hx.ne',Nat.cast_add_one,add_div,div_self hx.ne'] at hg
  have hf : (barrier18K (m+1))^2-(barrier18K m)^2 ≤ 2/(m:ℝ) := by
    rw [barrier18_K_sq (Nat.succ_pos _),barrier18_K_sq (by omega),Nat.cast_add_one]
    rw [show (2:ℝ)/(m:ℝ) = 2*(1/(m:ℝ)) by ring]
    linarith only [hg]
  linarith only [hf,mul_nonneg (show 0 ≤ barrier18K (m+1) from sqrt_nonneg _)
    (sub_nonneg.mpr he)]

theorem value18_displacement {k : ℝ} (hk : 0 < k) :
    k*(k-value18L k) - log k = (k-value18L k)^2/2 := by
  linarith only [(value18_sq hk).1]

end Selection
