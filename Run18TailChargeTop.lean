import Run18TailMassLeader
import Mathlib.Analysis.Convex.SpecificFunctions.Basic

/-! The defect of the top atom from its tangent at one admits
bounds even at a zero atom. -/
noncomputable section
open Real Set Filter
open scoped Topology
namespace Selection

variable {ι : Type*} {F : Filter ι} {b : ι → ℝ} {u h x t y m s : ℝ}

variable {n : ℕ} {p : Fin (n+1) → ℝ} {j : Fin (n+1)}

def tailcharge18A (u x : ℝ) := x^(1+u)-1+(1+u)*(1-x)

theorem tailcharge18_one (u : ℝ) : tailcharge18A u 1 = 0 := by
  simp [tailcharge18A]

theorem tailcharge18_bern (hu : 0 < u) (hv : u ≤ 1) (hx : 0 ≤ x) :
    u*(1-x) ≤ 1-x^u := by
  have ht := rpow_one_add_le_one_add_mul_self
    (s:=x-1) (by linarith only [hx]) hu.le hv
  rw [show 1+(x-1)=x by ring] at ht
  linarith only [ht]

theorem tailcharge18_top (hu : 0 < u) (hv : u ≤ 1) (hx : 0 ≤ x) :
    0 ≤ tailcharge18A u x ∧ tailcharge18A u x ≤ u*(1-x)^2 := by
  have hb := tailcharge18_bern hu hv hx
  have he : x^(1+u) = x*x^u := by
    rcases hx.eq_or_lt with h|h
    · rw [←h,zero_mul,Real.zero_rpow (by positivity : 1+u ≠ 0)]
    rw [rpow_add h,rpow_one]
  unfold tailcharge18A
  constructor
  · linarith only [tailmass18_top hx hu]
  rw [he]
  linarith only [mul_le_mul_of_nonneg_left hb hx]

end Selection
