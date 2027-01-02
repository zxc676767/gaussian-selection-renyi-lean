import Run18ShiftPairVector
import Run18RungResult

/-! A constant positive mass on an arbitrary collection of labels. -/
noncomputable section
open Real Set Filter
open scoped Topology
namespace Selection


variable {d r : ℕ} {p q : Fin d → ℝ} {m : ℝ} {s : Finset (Fin d)}

def fill18Pad (m : ℝ) (s : Finset (Fin d)) (i : Fin d) : ℝ :=
  if i ∈ s then m/s.card else 0

theorem fill18_sum (s : Finset (Fin d)) (x : ℝ) (f : ℝ → ℝ) (h : f 0 = 0) :
    ∑ i : Fin d, f (if i ∈ s then x else 0) = s.card*f x := by
  have he (i : Fin d) : f (if i ∈ s then x else 0) = if i ∈ s then f x else 0 := by
    split_ifs <;> simp only [h]
  simp [he,← Finset.sum_filter]

theorem fill18_feasible (hm : 0 < m) (hs : 0 < s.card) :
    fill18Pad m s ∈ shiftpair18Set d m := by
  refine ⟨fun i => ?_,?_⟩
  · unfold fill18Pad
    split_ifs <;> positivity
  exact (fill18_sum s (m/s.card) (fun x => x) rfl).trans
    (mul_div_cancel₀ _ (Nat.cast_pos.mpr hs).ne')

theorem fill18_value (m : ℝ) (hs : 0 < s.card) :
    shiftpair18Cost (fill18Pad m s) = m*(rung18P m s.card+1) := by
  unfold shiftpair18Cost fill18Pad
  rw [fill18_sum s _ _ shiftpair18_zero,shiftpair18F,← mul_assoc,
    mul_div_cancel₀ _ (Nat.cast_pos.mpr hs).ne',rung18P]

end Selection
