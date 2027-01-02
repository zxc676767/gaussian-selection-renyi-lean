import Run18PhaseMomentRow

/-! In the high-entropy range the trace integral with the two original vertex values sums every C¹ test of the objective over the stationary angles. -/
noncomputable section
open Real Set Filter
open scoped Topology
namespace Selection

variable {n k l m : ℕ} {α h u d : ℝ}

variable {upper : Bool}

variable {g : ℝ → ℝ} {a : ℝ}

open MeasureTheory

def phasemoment18K (k l m : ℕ) (α h : ℝ) (g : ℝ → ℝ) :=
  phasemoment18Weight (phasechart18F k l m α h) (orbit11Track k l m α h) g

def phasemoment18 (k l m : ℕ) (α h : ℝ) (g : ℝ → ℝ) :=
  (∫ t in (0:ℝ)..1, phasemoment18K k l m α h g t) -
    (g (orbit11Track (k+l) 0 m α h (1/2)) + g (orbit11Track k 0 (l+m) α h (1/2)))/2

theorem phasemoment18_result (ha : 1 < α) (hr : Orbit11Row upper k l m)
    (hk : 0 < k) (hl : 0 < l) (hm : 0 < m)
    (lo : log k < h) (hi : h < log ((k:ℝ)+l+m))
    (hh : log ↑(k+l : ℕ) < h) (hg : ContDiff ℝ 1 g) :
    IntervalIntegrable (phasemoment18K k l m α h g) volume 0 1 ∧
    phasemoment18 k l m α h g =
      ∑ t ∈ rootdirect18Row k l m α h, g (orbit11Track k l m α h t) := by
  obtain ⟨hint,he⟩ := phasemoment18_row ha hr hk hl hm lo hi hg ⟨le_rfl,zero_lt_one⟩
    (fun _ => hh) (fun _ h => h.shape.middle)
  refine ⟨hint,?_⟩
  rw [phasemoment18,phasemoment18K,he,if_pos rfl]
  ring

end Selection
