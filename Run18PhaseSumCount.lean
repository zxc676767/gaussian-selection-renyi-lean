import Run18PhaseSumSum
import Run18PhaseSumFinite

/-! With unit weight the integral on an arbitrary subinterval equals the open zero count plus the boundary correction. -/
noncomputable section
open Real Set Filter
open scoped Topology
namespace Selection

variable {n k l m : ℕ} {α h u d : ℝ}

variable {F g : ℝ → ℝ} {a b c x : ℝ}

open MeasureTheory

theorem phasesum18_unit (F : ℝ → ℝ) :
    phasecell18Weight F (fun _ => 1) = phasearc18R F := by
  funext t
  simp [phasecell18Weight]

theorem phasesum18_count (hab : a < b) (hf : AnalyticOnNhd ℝ F (Icc a b))
    (hs : (rootdepth18Set F a b).Finite) :
    rootmass18On (phasearc18R F) a b
      (((rootdepth18Set F a b).ncard : ℝ) + phasearc18Start F a - phasearc18End F b) := by
  have he := phasesum18_sum (g := fun _ => 1) hab hf
    (fun _ _ => contDiffAt_const) hs.toFinset (fun _ => hs.mem_toFinset)
  rw [Set.ncard_eq_toFinset_card _ hs]
  simpa [phasesum18_unit] using he

theorem phasesum18_result (hab : a < b) (hf : AnalyticOnNhd ℝ F (Icc a b))
    (hn : ∃ t ∈ Icc a b, F t ≠ 0) (hl : F a = 0) (hr : F b = 0) :
    IntervalIntegrable (phasearc18R F) volume a b ∧
      (∫ t in a..b, phasearc18R F t) - 1 = ((rootdepth18Set F a b).ncard : ℝ) := by
  obtain ⟨hi,he⟩ := phasesum18_count hab hf (phasesum18_finite hf hn)
  refine ⟨hi,?_⟩
  rw [he,phasearc18Start,phasearc18End,if_pos hl,if_pos hr]
  ring

end Selection
