import Run18PhaseSumCount

/-! Every tail integral differs from its open zero count by a number in (0,1], including a cut at a zero. -/
noncomputable section
open Real Set Filter
open scoped Topology
namespace Selection

variable {n k l m : ℕ} {α h u d : ℝ}

variable {F g : ℝ → ℝ} {a b c x : ℝ}

variable {j : ℕ} {y : ℝ}

def phaserank18C (F : ℝ → ℝ) (x : ℝ) :=
  ∫ t in x..1, phasearc18R F t

theorem phaserank18_mono (F : ℝ → ℝ) (h : x ≤ y) :
    rootdepth18Set F y 1 ⊆ rootdepth18Set F x 1 :=
  fun _ hz => ⟨⟨h.trans_lt hz.1.1,hz.1.2⟩,hz.2⟩

theorem phaserank18_bounds (F : ℝ → ℝ) (x : ℝ) :
    -(1/2 : ℝ) < phasearc18Start F x ∧ phasearc18Start F x ≤ 1/2 := by
  by_cases h : F x = 0
  · rw [phasearc18Start,if_pos h]
    norm_num
  rw [phasearc18Start,if_neg h]
  exact ⟨(phasearc18_bounds F x).1,(phasearc18_bounds F x).2.le⟩

theorem phaserank18_tail (hf : AnalyticOnNhd ℝ F (Ioc 0 1)) (hr : F 1 = 0)
    (hs : (rootdepth18Set F 0 1).Finite) (hx : x ∈ Ioo (0:ℝ) 1) :
    phaserank18C F x =
      ((rootdepth18Set F x 1).ncard : ℝ) + phasearc18Start F x + 1/2 := by
  have ht : AnalyticOnNhd ℝ F (Icc x 1) :=
    fun t h => hf t ⟨hx.1.trans_le h.1,h.2⟩
  have he := (phasesum18_count hx.2 ht (hs.subset (phaserank18_mono F hx.1.le))).2
  rw [phaserank18C,he,phasearc18End,if_pos hr,sub_neg_eq_add]

end Selection
