import Run18TwinOpenCost

/-! Feasibility is locally constant off the logarithmic levels and each feasible cost is continuous there. -/
noncomputable section
open Real Set Filter
open scoped Topology
namespace Selection

variable {n k l m : ℕ} {α h u d : ℝ}

variable {x y a b : ℝ} {f g : ℝ → ℝ} {i j r : ℕ}

def TwinOpen18Cell (n : ℕ) (h : ℝ) := ∀ i : ℕ, i ≤ n → h ≠ log i

theorem twinopen18_feasible (hh : 0 < h) (he : TwinOpen18Cell n h)
    (hs : List12Slot n h i) :
    2 ≤ i ∧ h < log i ∧ ∀ᶠ t in 𝓝 h, List12Slot n t i := by
  have hlt := (hs.2.2.resolve_left (he i hs.2.1)).2
  have h₁ := hs.1
  have hi' : 1 < (i:ℝ) := (Real.log_pos_iff (by positivity)).mp (hh.trans hlt)
  refine ⟨by exact_mod_cast hi',hlt,?_⟩
  filter_upwards [Ioo_mem_nhds hh hlt] with t ht
  exact ⟨hs.1,hs.2.1,Or.inr ht⟩

theorem twinopen18_cont (ha : 1 < α) (hh : 0 < h) (he : TwinOpen18Cell n h)
    (hs : List12Slot n h i) : ContinuousAt (fun t => list12Cost α t i) h := by
  obtain ⟨h₂,hu,_⟩ := twinopen18_feasible hh he hs
  obtain ⟨m,rfl⟩ : ∃ m, i = m+1 := ⟨i-1,by omega⟩
  exact twinopen18_cost ha (by omega) hh hu (he m ((Nat.le_succ _).trans hs.2.1))

theorem twinopen18_absent (hh : 0 < h) (hs : ¬List12Slot n h i) :
    ∀ᶠ t in 𝓝 h, ¬List12Slot n t i := by
  by_cases e : log i < h
  · filter_upwards [Ioi_mem_nhds e] with t ht hu
    exact (not_le.mpr ht) (hu.2.2.elim Eq.le (fun h' => h'.2.le))
  filter_upwards with t ht
  apply hs
  exact ⟨ht.1,ht.2.1,(le_of_not_gt e).eq_or_lt.imp_right fun h' => ⟨hh,h'⟩⟩

end Selection
