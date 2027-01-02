import Run18AngleCountWindow
import Run18AngleCutResult

/-! The number of stationary angles comes from a single phase integral with an explicit lower limit and an integer ceiling. -/
noncomputable section
open Real Set Filter
open scoped Topology
namespace Selection

variable {n k l m : ℕ} {α h u d : ℝ}

variable {upper : Bool}

variable {x y : ℝ} {N j : ℕ}

open MeasureTheory

def anglecount18Start (k l m : ℕ) (α h : ℝ) :=
  if log ↑(k+l : ℕ) < h then 0 else anglefloor18Cut α (k+l+m)

def anglecount18N (k l m : ℕ) (α h : ℝ) :=
  ⌈phaserank18C (scaletable18F k l m α h) (anglecount18Start k l m α h)⌉₊ - 1

theorem anglecount18_start (ha : 1 < α) (hl : 0 < l) :
    anglecount18Start k l m α h ∈ Ico (0:ℝ) 1 ∧
    (anglecount18Start k l m α h = 0 → log ↑(k+l : ℕ) < h) ∧
    ∀ t, Orbit11Root k l m α h t → anglecount18Start k l m α h < t := by
  unfold anglecount18Start
  split
  · rename_i hh
    exact ⟨⟨le_rfl,zero_lt_one⟩,fun _ => hh,fun _ R => R.shape.middle⟩
  rename_i hh
  have hx := anglecut18_unit ha (k+l+m)
  exact ⟨⟨hx.1.le,hx.2⟩,fun e => (hx.1.ne' e).elim,
    fun _ R => anglefloor18_result ha hl R (not_lt.mp hh)⟩

theorem anglecount18_result (ha : 1 < α) (hr : Orbit11Row upper k l m)
    (hk : 0 < k) (hl : 0 < l) (hm : 0 < m)
    (lo : log k < h) (hi : h < log ((k:ℝ)+l+m)) :
    IntervalIntegrable (phasearc18R (scaletable18F k l m α h)) volume
      (anglecount18Start k l m α h) 1 ∧
      anglecount18N k l m α h = {u | Orbit11Root k l m α h u}.ncard := by
  obtain ⟨hx,h₀,hs⟩ := anglecount18_start (k := k) (m := m) (h := h) ha hl
  obtain ⟨hi',hn⟩ := anglecount18_window ha hr hk hl hm lo hi hx h₀ hs
  exact ⟨hi',by rw [anglecount18N,hn,Nat.add_sub_cancel,rootdirect18_count ha hr hk hl hm lo hi]⟩

end Selection
