import Run18PolyCost
import Run18PolyLaw

/-! Dimension tests from a common bound on both gaps. -/
noncomputable section
open Real Set
namespace Selection

variable {n : ℕ} [NeZero n] {a : ℝ}

theorem poly18_improved (ha : 1 < a) (hs : a ≤ 1.23)
    (hn : 0.92 ≤ (a-1)^2 * log n) :
    ∀ h ∈ Ioo 0 (log n), Peak18Exact n a h := by
  have hb := sub_pos.mpr ha
  have hr : 0 < poly18Radius (a-1) := by exact poly18_positive hb
  have he : 0 < rankElementary (poly18Radius (a-1)) := by unfold rankElementary; positivity
  apply poly18_joint_test ha hs
  apply (log_lt_log_iff he (Nat.cast_pos.mpr (NeZero.pos n))).mp
  exact lt_of_mul_lt_mul_left ((poly18_log hb (by linarith)).trans_le hn) (sq_nonneg _)

theorem poly18_all (ha : 1 < a) (hn : 0.92 ≤ (a-1)^2 * log n) :
    ∀ h ∈ Ioo 0 (log n), Peak18Exact n a h := by
  rcases le_total a 1.23 with hs|hs
  · exact poly18_improved ha hs hn
  have hr : Peak18Range n a := by
    by_cases ht : n = 3
    · refine Or.inl (Or.inl ?_)
      by_contra! h
      rw [ht] at hn
      have hu : log (↑(3 : ℕ) : ℝ) ≤ 2 := by
        have hv := log_le_sub_one_of_pos (show 0 < (3:ℝ) by norm_num)
        norm_num
        linarith only [hv]
      have hb : (a-1)^2 ≤ 1/4 := by
        nlinarith only [mul_self_le_mul_self (sub_nonneg.mpr ha.le)
          (show a-1 ≤ 1/2 by linarith only [h])]
      have hv : (a-1)^2 * log (↑(3 : ℕ) : ℝ) ≤ 1/2 :=
        (mul_le_mul_of_nonneg_left hu (sq_nonneg _)).trans (by linarith only [hb])
      exact (by norm_num : ¬(0.92:ℝ) ≤ 1/2) (hn.trans hv)
    exact Or.inr (Or.inr ⟨ht,hs⟩)
  exact fun _ hh => peak18_exact ha hh hr

end Selection
