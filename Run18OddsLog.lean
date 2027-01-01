import Run18OddsScale
import Run18OddsLaw
import Run18Dimension

/-! The two-label odds estimate halves the limiting constant. -/
noncomputable section
open Real Set Filter
open scoped Topology
namespace Selection

variable {b a : ℝ} {n : ℕ} [NeZero n]

theorem peak18_joint_log (hb : 0 < b) (h : b ≤ 0.23) :
    b^2 * log (rankElementary (peak18Radius b)) < peak18Cost b := by
  have ht : 0 < peak18Radius b := lt_max_of_lt_right (by positivity)
  have he : 0 < peak18Radius b * √(2*π) := by positivity
  have hf := log_lt_log he (peak18_joint_prefactor hb h)
  rw [log_exp] at hf
  rw [rankElementary,log_mul he.ne' (exp_pos _).ne',log_exp]
  calc
    _ < b^2 * ((2+1/(4*b)) + (peak18Radius b)^2/2) :=
      mul_lt_mul_of_pos_left (add_lt_add_right hf _) (sq_pos_of_pos hb)
    _ = peak18Cost b := by
      unfold peak18Cost
      rw [←peak18_rescale hb]
      field_simp
      ring

theorem peak18_cost_limit : Tendsto peak18Cost (𝓝[>] 0) (𝓝 (π/8)) := by
  have hc : Continuous peak18Cost := by
    unfold peak18Cost peak18Joint
    fun_prop
  have he : peak18Cost 0 = π/8 := by
    simp only [peak18Cost,peak18Joint,sqrt_zero,mul_zero,zero_mul,zero_add,
      max_eq_left (by positivity : 0 ≤ √π/2),div_pow,sq_sqrt pi_pos.le]
    ring
  rw [←he]
  exact hc.continuousAt.continuousWithinAt

theorem peak18_improved (ha : 1 < a) (hs : a ≤ 1.23)
    (hn : peak18Cost (a-1) ≤ (a-1)^2 * log n) :
    ∀ h ∈ Ioo 0 (log n), Peak18Exact n a h := by
  have hb := sub_pos.mpr ha
  have hr : 0 < peak18Radius (a-1) := lt_max_of_lt_right (by positivity)
  have he : 0 < rankElementary (peak18Radius (a-1)) := by unfold rankElementary; positivity
  apply peak18_joint_test ha
  apply (log_lt_log_iff he (Nat.cast_pos.mpr (NeZero.pos n))).mp
  exact lt_of_mul_lt_mul_left ((peak18_joint_log hb (by linarith)).trans_le hn) (sq_nonneg _)

end Selection

