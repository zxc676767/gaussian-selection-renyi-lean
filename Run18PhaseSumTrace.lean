import Run18PhaseSumSum
import Run18PhaseSumFinite

/-! A trace formula with arbitrary C¹ weights. Analyticity and one nonzero value supply the finite zero set. -/
noncomputable section
open Real Set Filter
open scoped Topology
namespace Selection

variable {n k l m : ℕ} {α h u d : ℝ}

variable {F g : ℝ → ℝ} {a b c x : ℝ}

open MeasureTheory

theorem phasesum18_formula (hab : a < b) (hf : AnalyticOnNhd ℝ F (Icc a b))
    (hn : ∃ t ∈ Icc a b, F t ≠ 0) (hg : ∀ t ∈ Icc a b, ContDiffAt ℝ 1 g t) :
    rootmass18On (phasecell18Weight F g) a b
      ((∑ t ∈ (phasesum18_finite hf hn).toFinset, g t) +
        g a * phasearc18Start F a - g b * phasearc18End F b) :=
  phasesum18_sum hab hf hg _ (fun _ => (phasesum18_finite hf hn).mem_toFinset)

def phasesum18Trace (F g : ℝ → ℝ) (a b : ℝ) :=
  (∫ x in a..b, phasecell18Weight F g x) - (g a + g b)/2

theorem phasesum18_trace (hab : a < b) (hf : AnalyticOnNhd ℝ F (Icc a b))
    (hn : ∃ t ∈ Icc a b, F t ≠ 0) (hl : F a = 0) (hr : F b = 0)
    (hg : ∀ t ∈ Icc a b, ContDiffAt ℝ 1 g t) :
    IntervalIntegrable (phasecell18Weight F g) volume a b ∧
      phasesum18Trace F g a b = ∑ t ∈ (phasesum18_finite hf hn).toFinset, g t := by
  obtain ⟨hi,he⟩ := phasesum18_formula hab hf hn hg
  refine ⟨hi,?_⟩
  rw [phasesum18Trace,he,phasearc18Start,phasearc18End,if_pos hl,if_pos hr]
  ring

end Selection
