import Run18RateShapeBase
import Run18TraceCrossValue

/-! For a branch of equally weighted followers the new vector is determined exactly by its sum. -/
noncomputable section
open Real Set Filter
open scoped Topology
namespace Selection

variable {ι : Type*} {F : Filter ι} {b : ι → ℝ} {u h x t y m s : ℝ}

variable {n : ℕ} {p : Fin (n+1) → ℝ} {j : Fin (n+1)}

variable {r g f : ι → ℝ} {N : ι → ℕ}

variable {a ε : ℝ} {l : ℕ}

theorem ratecross18_flat (n : ℕ) [NeZero n]
    (hs : rateshape18V (trcross18P n u h) 0 u h ∈ shiftpair18Set n (ratedil18M u h)) :
    rateshape18V (trcross18P n u h) 0 u h = fun _ => ratedil18M u h / (n:ℝ) := by
  have hv := hs.2
  have hn : (n:ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (NeZero.ne n)
  simp only [rateshape18V,trcross18_delete,Finset.sum_const,Finset.card_univ,
    Fintype.card_fin,nsmul_eq_mul] at hv
  funext k
  rw [rateshape18V,trcross18_delete,← hv]
  exact (mul_div_cancel_left₀ _ hn).symm

end Selection
