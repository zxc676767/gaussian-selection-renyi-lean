import Run18AngleCountResult
import Run18PhaseMomentResult

/-! A weighted trace starting at a point known before any angular roots or ranks are computed. -/
noncomputable section
open Real Set Filter
open scoped Topology
namespace Selection

variable {n k l m : ℕ} {α h u d : ℝ}

variable {upper : Bool}

open MeasureTheory
variable {g : ℝ → ℝ}

def angletrace18T (k l m : ℕ) (α h : ℝ) (g : ℝ → ℝ) :=
  let a := anglecount18Start k l m α h
  (∫ t in a..1, phasemoment18K k l m α h g t) -
    (if a = 0 then g (orbit11Track (k+l) 0 m α h (1/2))/2
     else g (orbit11Track k l m α h a) * phasearc18Start (phasechart18F k l m α h) a) -
    g (orbit11Track k 0 (l+m) α h (1/2))/2

theorem angletrace18_row (ha : 1 < α) (hr : Orbit11Row upper k l m)
    (hk : 0 < k) (hl : 0 < l) (hm : 0 < m)
    (lo : log k < h) (hi : h < log ((k:ℝ)+l+m)) (hg : ContDiff ℝ 1 g) :
    IntervalIntegrable (phasemoment18K k l m α h g) volume (anglecount18Start k l m α h) 1 ∧
    angletrace18T k l m α h g =
      ∑ t ∈ rootdirect18Row k l m α h, g (orbit11Track k l m α h t) := by
  obtain ⟨hx,hz,hs⟩ := anglecount18_start (k := k) (m := m) (h := h) ha hl
  obtain ⟨hint,he⟩ := phasemoment18_row ha hr hk hl hm lo hi hg hx hz hs
  refine ⟨hint,?_⟩
  unfold angletrace18T
  dsimp only
  rw [phasemoment18K,he]
  ring

end Selection
