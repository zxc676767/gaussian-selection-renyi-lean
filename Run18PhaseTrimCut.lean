import Run18PhaseRankResult

/-! An explicit positive cut preceding all zeros, with an independent branch for the empty set. -/
noncomputable section
open Real Set Filter
open scoped Topology
namespace Selection

variable {n k l m : ℕ} {α h u d : ℝ}

variable {F g : ℝ → ℝ} {a b c x : ℝ}

variable {j : ℕ} {y : ℝ}

def phasetrim18Cut (F : ℝ → ℝ) (n : ℕ) :=
  if n = 0 then 1/2 else phaserank18At F n / 2

theorem phasetrim18_cut (hf : AnalyticOnNhd ℝ F (Ioc 0 1)) (hr : F 1 = 0)
    (hs : (rootdepth18Set F 0 1).Finite) (hn : (rootdepth18Set F 0 1).ncard = n) :
    phasetrim18Cut F n ∈ Ioo (0:ℝ) 1 ∧
      ∀ t ∈ rootdepth18Set F 0 1, phasetrim18Cut F n < t := by
  cases n with
  | zero =>
    rw [phasetrim18Cut,if_pos rfl]
    refine ⟨by norm_num,?_⟩
    intro t ht
    have hl := phaserank18_lt hs ht le_rfl ht.1.1
    omega
  | succ j =>
    have hj : j < (rootdepth18Set F 0 1).ncard := by omega
    obtain ⟨hx,hxi,_⟩ := phaserank18_result hf hr hs hj
    rw [phasetrim18Cut,if_neg (Nat.succ_ne_zero _)]
    have hp := hx.1.1
    have hu := hx.1.2
    refine ⟨⟨by linarith,by linarith⟩,?_⟩
    intro t ht
    apply lt_of_lt_of_le (half_lt_self hp)
    by_contra! h
    have hl := phaserank18_lt hs hx ht.1.1.le h
    have hb := phaserank18_lt hs ht le_rfl ht.1.1
    unfold phaserank18Index at hxi
    omega

end Selection
