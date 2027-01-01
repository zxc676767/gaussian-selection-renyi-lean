import Run18SharpFinal
import Run18Screen

/-! The improved cutoff needs only one quadratic root. -/
noncomputable section
open Real Set
namespace Selection

def sharp18Delta (C : ℝ) := min 0.23 (run18Root (1.8+8/π) 2.23 (C-π/8))

def sharp18Cutoff (C : ℝ) : ℕ :=
  if 1.14 ≤ C then 0 else ⌊rankElementary (sharp18Radius (sharp18Delta C))⌋₊

variable {C a b c : ℝ}

theorem sharp18_delta (hc : π/8 < C) : 0 < sharp18Delta C ∧
    ∀ b : ℝ, 0 < b → (b ≤ sharp18Delta C ↔ b ≤ 0.23 ∧ sharp18Cost b ≤ C) := by
  have hp : (0:ℝ) < 1.8+8/π := by positivity
  refine ⟨lt_min (by norm_num) (run18_root_pos hp (by norm_num) (sub_pos.mpr hc)),?_⟩
  intro b hb
  rw [sharp18Delta,le_min_iff,run18_root_iff hp (by norm_num) (sub_pos.mpr hc) hb,sharp18Cost]
  exact and_congr_right fun _ => by constructor <;> intro h <;> linarith only [h]

theorem sharp18_decreasing (hb : 0 < b) (h : b ≤ c) :
    rankElementary (sharp18Radius c) ≤ rankElementary (sharp18Radius b) := by
  have hf := peak18_floor_pos
  have hc := hb.trans_le h
  have hv : sharp18Radius c ≤ sharp18Radius b :=
    add_le_add le_rfl (one_div_le_one_div_of_le (mul_pos hb hf) (mul_le_mul_of_nonneg_right h hf.le))
  have hx : 0 ≤ sharp18Radius c := by unfold sharp18Radius;positivity
  have hy := hx.trans hv
  unfold rankElementary
  apply mul_le_mul (mul_le_mul_of_nonneg_right hv (sqrt_nonneg _)) _ (exp_pos _).le (by positivity)
  exact Real.exp_le_exp.mpr (div_le_div_of_nonneg_right (pow_le_pow_left₀ hx hv 2) (by norm_num))

theorem sharp18_explicit (hc : π/8 < C) (n : ℕ) [NeZero n] (hn : sharp18Cutoff C < n)
    (ha : 1 < a) (ht : C ≤ (a-1)^2 * log n) :
    ∀ h ∈ Ioo 0 (log n), Peak18Exact n a h := by
  unfold sharp18Cutoff at hn
  split_ifs at hn with h
  · exact sharp18_all ha (h.trans ht)
  obtain ⟨hp,hq⟩ := sharp18_delta hc
  rcases le_total (a-1) (sharp18Delta C) with he|he
  · obtain ⟨hs,hu⟩ := (hq _ (sub_pos.mpr ha)).mp he
    exact sharp18_improved ha (by linarith only [hs]) (hu.trans ht)
  exact sharp18_joint_test ha ((sharp18_decreasing hp he).trans_lt (Nat.lt_of_floor_lt hn))

end Selection
