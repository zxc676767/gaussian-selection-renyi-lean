import Run18PhaseTrimRow
import Run18PhaseMomentResult

/-! Exact weighted Gaussian trace from positive lower limits only, at every admissible entropy. -/
noncomputable section
open Real Set Filter
open scoped Topology
namespace Selection

variable {n k l m : ℕ} {α h u d : ℝ}

variable {upper : Bool}

variable {g : ℝ → ℝ} {a : ℝ}

open MeasureTheory

def phasetrim18 (k l m : ℕ) (α h : ℝ) (g : ℝ → ℝ) :=
  let a := phasetrim18A k l m α h
  (∫ t in a..1, phasemoment18K k l m α h g t) -
    g (orbit11Track k l m α h a) * phasearc18Start (phasechart18F k l m α h) a -
    g (orbit11Track k 0 (l+m) α h (1/2))/2

theorem phasetrim18_trace (ha : 1 < α) (hr : Orbit11Row upper k l m)
    (hk : 0 < k) (hl : 0 < l) (hm : 0 < m)
    (lo : log k < h) (hi : h < log ((k:ℝ)+l+m)) (hg : ContDiff ℝ 1 g) :
    IntervalIntegrable (phasemoment18K k l m α h g) volume (phasetrim18A k l m α h) 1 ∧
    phasetrim18 k l m α h g =
      ∑ t ∈ rootdirect18Row k l m α h, g (orbit11Track k l m α h t) := by
  obtain ⟨hx,hc⟩ := phasetrim18_row ha hr hk hl hm lo hi
  obtain ⟨hint,he⟩ := phasemoment18_row ha hr hk hl hm lo hi hg
    ⟨hx.1.le,hx.2⟩ (fun h => (hx.1.ne' h).elim) hc
  refine ⟨hint,?_⟩
  rw [if_neg hx.1.ne'] at he
  unfold phasetrim18
  dsimp only
  rw [phasemoment18K,he]
  ring

end Selection
