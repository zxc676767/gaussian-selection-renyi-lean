import Run18Log
import Run18PeakLaw

/-! Effective stopping at depth one simultaneously for all interior
entropies. This also covers the three-label dimension. -/
noncomputable section
open Real Set
namespace Selection

variable {n : ℕ} [NeZero n] {a h : ℝ}

theorem peak18_cut (ha : 1 < a) (hn : 4 ≤ (a-1)^2 * log n) : Peak18Range n a := by
  rcases le_total a 1.23 with hs|hs
  · have h := peak18_rate_le (sub_pos.mpr ha) (by linarith only [hs])
    exact Or.inl (peak18_log_test ha hs (h.le.trans hn))
  by_cases ht : n = 3
  · refine Or.inl (Or.inl ?_)
    by_contra! h
    rw [ht] at hn
    have hu : log (↑(3 : ℕ) : ℝ) ≤ 2 := by
      have hv := log_le_sub_one_of_pos (show 0 < (3:ℝ) by norm_num)
      norm_num
      linarith only [hv]
    have hb : (a-1)^2 ≤ 1 := by
      nlinarith only [mul_self_le_mul_self (sub_nonneg.mpr ha.le)
        (show a-1 ≤ 1 by linarith only [h])]
    linarith only [hn,mul_le_mul_of_nonneg_left hu (sq_nonneg (a-1)),hb]
  exact Or.inr (Or.inr ⟨ht,hs⟩)

theorem peak18_uniform (ha : 1 < a) (hn : 4 ≤ (a-1)^2 * log n) :
    ∀ h ∈ Ioo 0 (log n), Peak18Exact n a h :=
  fun _ hh => peak18_exact ha hh (peak18_cut ha hn)

theorem peak18_refined (ha : 1 < a) (hs : a ≤ 1.23)
    (hn : peak18Rate (a-1) ≤ (a-1)^2 * log n) :
    ∀ h ∈ Ioo 0 (log n), Peak18Exact n a h :=
  fun _ hh => peak18_exact ha hh (Or.inl (peak18_log_test ha hs hn))

theorem peak18_exception (ha : 1 < a) (hh : h ∈ Ioo 0 (log n))
    (he : ¬ Peak18Exact n a h) :
    (a-1)^2 * log n < 4 ∧ (a ≤ 1.23 → (a-1)^2 * log n < peak18Rate (a-1)) :=
  ⟨lt_of_not_ge fun hc => he (peak18_uniform ha hc h hh),
   fun hs => lt_of_not_ge fun hc => he (peak18_refined ha hs hc h hh)⟩

end Selection

