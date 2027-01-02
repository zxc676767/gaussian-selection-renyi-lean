import Mathlib.Analysis.Convex.Slope
import Mathlib.Analysis.Calculus.MeanValue
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

/-! Secant comparisons on unequal intervals. The main interval can be arbitrarily short. -/
noncomputable section
open Real Set Filter
open scoped Topology
namespace Selection

variable {x y z t m D L δ ε : ℝ} {A B U V : ℝ → ℝ} {s : Set ℝ}
variable {ι : Type*} {F : Filter ι}

def sec18S (V : ℝ → ℝ) (x y : ℝ) := (V y-V x)/(y-x)

theorem sec18_mean (h : x < y) (hf : ∀ t ∈ Icc x y, HasDerivAt V (U t) t) :
    ∃ t ∈ Ioo x y, sec18S V x y = U t := by
  have hc : ContinuousOn V (Icc x y) := fun t ht => (hf t ht).continuousAt.continuousWithinAt
  obtain ⟨t,ht,he⟩ := exists_hasDerivAt_eq_slope V U h hc
    (fun t ht => hf t (Ioo_subset_Icc_self ht))
  exact ⟨t,ht,he.symm⟩

theorem sec18_diff (A B : ℝ → ℝ) (x y : ℝ) :
    sec18S (fun z => A z - B z) x y = sec18S A x y - sec18S B x y := by
  unfold sec18S
  ring

theorem sec18_mix (A : ℝ → ℝ) (hx : x < y) (hy : y < z) :
    (z-x) * sec18S A x z = (y-x)*sec18S A x y + (z-y)*sec18S A y z := by
  unfold sec18S
  rw [mul_div_cancel₀ _ (sub_pos.mpr (hx.trans hy)).ne',mul_div_cancel₀ _ (sub_pos.mpr hx).ne',
    mul_div_cancel₀ _ (sub_pos.mpr hy).ne']
  ring

end Selection
