import PowerGain
import Mathlib.Analysis.Convex.SpecificFunctions.Basic

/-! Keeping the sum of failure probabilities fixed while changing
the number of independent trials. -/
noncomputable section
open Real Set Filter
open scoped Topology
namespace Selection


variable {m l : ℕ} {a b : ℝ}

def dilation18Base (m l : ℕ) (a : ℝ) := 1-((m:ℝ)/l)*(1-a)

theorem dilation18_base (hm : 0 < m) (hl : m ≤ l) (ha : a ∈ Ioc 0 1) :
    dilation18Base m l a ∈ Ioc 0 1 := by
  have hp : 0 < (l:ℝ) := Nat.cast_pos.mpr (hm.trans_le hl)
  have hq : (m:ℝ)/l ≤ 1 := (div_le_one hp).mpr (by exact_mod_cast hl)
  have ht := sub_nonneg.mpr ha.2
  unfold dilation18Base
  exact ⟨by linarith only [mul_le_of_le_one_left ht hq,ha.1],
    sub_le_self _ (mul_nonneg (by positivity) ht)⟩

theorem dilation18_power (hm : 0 < m) (hl : m ≤ l) (ha : a ∈ Ioc 0 1) :
    a^m ≤ (dilation18Base m l a)^l := by
  have hp : 0 < (l:ℝ) := Nat.cast_pos.mpr (hm.trans_le hl)
  have hq : (m:ℝ)/l ≤ 1 := (div_le_one hp).mpr (by exact_mod_cast hl)
  have ht := strictConcaveOn_log_Ioi.concaveOn.2
    (show (1:ℝ) ∈ Ioi 0 by norm_num) (show a ∈ Ioi 0 from ha.1)
    (sub_nonneg.mpr hq) (show 0 ≤ (m:ℝ)/l by positivity) (sub_add_cancel _ _)
  simp only [smul_eq_mul,log_one,mul_zero,zero_add,
    show (1-(m:ℝ)/l)*1+((m:ℝ)/l)*a = dilation18Base m l a by unfold dilation18Base; ring] at ht
  apply (log_le_log_iff (pow_pos ha.1 _) (pow_pos (dilation18_base hm hl ha).1 _)).mp
  rw [log_pow,log_pow]
  have he := mul_le_mul_of_nonneg_left ht hp.le
  rwa [← mul_assoc,mul_div_cancel₀ _ hp.ne'] at he

end Selection
