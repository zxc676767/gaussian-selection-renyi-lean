import Run18BarrierGap
import Run18BarrierPinch

/-! Positivity of the coefficient at the explicit starting scale. -/
noncomputable section
open Real
namespace Selection

theorem barrier18_range {k : ℝ} (hk : 1 ≤ k)
    (hlk : 2*barrier18B ≤ bin18Lambda*k) :
    0 < barrier18L k ∧ barrier18L k ≤ bin18Lambda := by
  have hp := lt_of_lt_of_le zero_lt_one hk
  have ht := log_pos (by norm_num : (1:ℝ) < 2)
  have hg := log_nonneg hk
  have hc : 0 ≤ barrier18C/log 2 := by unfold barrier18C;positivity
  have hm := barrier18_z_loss hk
  rw [barrier18_z_pdf hk,barrier18_z_sq hk] at hm
  have hs := mul_le_mul_of_nonneg_left hm hc
  rw [←mul_div_assoc (barrier18C/log 2) 2 k,mul_comm (barrier18C/log 2) 2] at hs
  have hb : 2*(barrier18C/log 2)/k ≤ bin18Lambda/2 := by
    apply (div_le_iff₀ hp).mpr
    unfold barrier18B at hlk
    linarith only [hlk]
  unfold barrier18L
  exact ⟨by linarith only [hs,hb,bin18_lambda],sub_le_self _ (mul_nonneg hc (by positivity))⟩

theorem barrier18_floor {n : ℕ} [NeZero n] {a : ℝ}
    (hn : 2 < n) (ha : 1 < a) (hr : Barrier18Race n a)
    (hk : 1 ≤ barrier18K (n-1))
    (hlk : 2*barrier18B ≤ bin18Lambda*barrier18K (n-1)) :
    bin18Lambda < 4*(a-1)*barrier18K (n-1) := by
  have hp := lt_of_lt_of_le zero_lt_one hk
  have hh : barrier18B/barrier18K (n-1) ≤ bin18Lambda/2 :=
    (div_le_iff₀ hp).mpr (by linarith only [hlk])
  have hu := mul_le_mul_of_nonneg_left (barrier18_z_le hk) (sub_nonneg.mpr ha.le)
  linarith only [hu,hh,barrier18_two_terms hn ha hr hk]

end Selection
