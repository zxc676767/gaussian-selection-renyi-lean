import Run18PhaseRankResult

/-! The first zero length gives an exact stopping rule, including rows without stationary angles. -/
noncomputable section
open Real Set Filter
open scoped Topology
namespace Selection

variable {n k l m : ℕ} {α h u d : ℝ}

variable {F g : ℝ → ℝ} {a b c x : ℝ}

variable {j : ℕ} {y : ℝ}

theorem phasecap18_empty {P : ℝ → Prop}
    (h : ∀ t ∈ Ioo (0:ℝ) 1, ¬ P t) : orbit11Length P = 0 := by
  have he : {t : ℝ | t ∈ Ioo (0:ℝ) 1 ∧ P t} = ∅ := by
    ext t
    exact iff_false_intro (fun ht => h t ht.1 ht.2)
  rw [orbit11Length,he]
  simp

theorem phasecap18_stop (hf : AnalyticOnNhd ℝ F (Ioc 0 1)) (hr : F 1 = 0)
    (hs : (rootdepth18Set F 0 1).Finite) (hj : (rootdepth18Set F 0 1).ncard ≤ j) :
    phaserank18At F (j+1) = 0 := by
  apply phasecap18_empty
  intro t ht
  rw [phaserank18_cut hf hr hs ht]
  have hu := Set.ncard_le_ncard (phaserank18_mono F ht.1.le) hs
  exact fun h => Nat.not_succ_le_self _ (h.trans (hu.trans hj))

theorem phasecap18_pos (hf : AnalyticOnNhd ℝ F (Ioc 0 1)) (hr : F 1 = 0)
    (hs : (rootdepth18Set F 0 1).Finite) (j : ℕ) :
    0 < phaserank18At F (j+1) ↔ j < (rootdepth18Set F 0 1).ncard := by
  constructor
  · intro hp
    by_contra! h
    rw [phasecap18_stop hf hr hs h] at hp
    exact lt_irrefl _ hp
  intro hj
  exact (phaserank18_result hf hr hs hj).1.1.1

end Selection
