import Run18Quadratic

/-! A closed dimension cutoff for every C above π/8. -/
noncomputable section
open Real Set
namespace Selection

def run18Delta (C : ℝ) := min 0.23
  (min (run18Root run18Quadratic (13/4) (C-π/8)) (run18Root 2 (33/4) C))

def run18Cutoff (C : ℝ) := if 2.01 ≤ C then 0 else run18Limit (run18Delta C)

variable {C b a : ℝ} {n : ℕ}

theorem run18_delta_pos (hc : π/8 < C) : 0 < run18Delta C := by
  have h0 : 0 < C := lt_trans (by positivity) hc
  have hp : 0 < run18Quadratic := by unfold run18Quadratic; positivity
  exact lt_min (by norm_num) (lt_min (run18_root_pos hp (by norm_num) (sub_pos.mpr hc))
    (run18_root_pos (by norm_num) (by norm_num) h0))

theorem run18_delta_iff (hc : π/8 < C) (hb : 0 < b) :
    b ≤ run18Delta C ↔ b ≤ 0.23 ∧ peak18Cost b ≤ C := by
  have h0 : 0 < C := lt_trans (by positivity) hc
  have hp : 0 < run18Quadratic := by unfold run18Quadratic; positivity
  rw [run18Delta,le_min_iff,le_min_iff,
    run18_root_iff hp (by norm_num) (sub_pos.mpr hc) hb,
    run18_root_iff (by norm_num) (by norm_num) h0 hb,run18_cost_eq hb,max_le_iff]
  constructor
  · rintro ⟨hs,h1,h2⟩
    exact ⟨hs,by linarith only [h1],h2⟩
  rintro ⟨hs,h1,h2⟩
  exact ⟨hs,by linarith only [h1],h2⟩

theorem run18_screen (hc : π/8 < C) (ha : 1 < a) (hn : run18Cutoff C < n)
    (ht : C ≤ (a-1)^2 * log n) : Run18Easy n a := by
  unfold run18Cutoff at hn
  split_ifs at hn with h
  · exact Or.inr (Or.inr (Or.inl (h.trans ht)))
  rcases le_total (a-1) (run18Delta C) with he|he
  · obtain ⟨hs,hu⟩ := (run18_delta_iff hc (sub_pos.mpr ha)).mp he
    exact Or.inr (Or.inr (Or.inr (Or.inl ⟨by linarith only [hs],hu.trans ht⟩)))
  exact run18_tail_test (run18_delta_pos hc) (by linarith only [he]) hn

theorem peak18_explicit (hc : π/8 < C) (n : ℕ) [NeZero n] (hn : run18Cutoff C < n)
    (ha : 1 < a) (ht : C ≤ (a-1)^2 * log n) :
    ∀ h ∈ Ioo 0 (log n), Peak18Exact n a h :=
  fun _ hh => run18_direct ha ⟨hh,run18_screen hc ha hn ht⟩

end Selection
