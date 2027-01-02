import Run18RateScaleBase
import Mathlib.Analysis.Calculus.DSlope

/-! A derivative transfers a normalized difference even when the increment vanishes on part of the filter. -/
noncomputable section
open Real Set Filter
open scoped Topology
namespace Selection

variable {ι : Type*} {F : Filter ι} {b : ι → ℝ} {u h x t y m s : ℝ}

variable {n : ℕ} {p : Fin (n+1) → ℝ} {j : Fin (n+1)}

variable {r g f : ι → ℝ} {N : ι → ℕ}

variable {a ε : ℝ} {l : ℕ}

theorem ratescale18_comp {φ : ℝ → ℝ}
    (hd : HasDerivAt φ y x) (hf : Tendsto f F (𝓝 x))
    (ha : Tendsto (fun i => (f i-x)/r i) F (𝓝 a)) :
    Tendsto (fun i => (φ (f i)-φ x)/r i) F (𝓝 (a*y)) := by
  have ht := ((continuousAt_dslope_same.mpr hd.differentiableAt).tendsto.comp hf)
  rw [dslope_same,hd.deriv] at ht
  apply (ha.mul ht).congr'
  filter_upwards with i
  change (f i-x)/r i * dslope φ x (f i) = _
  rw [div_mul_eq_mul_div,← smul_eq_mul,sub_smul_dslope]

theorem ratescale18_comp_zero {φ : ℝ → ℝ}
    (hd : DifferentiableAt ℝ φ x) (hf : Tendsto f F (𝓝 x))
    (ha : Tendsto (fun i => (f i-x)/r i) F (𝓝 0)) :
    Tendsto (fun i => (φ (f i)-φ x)/r i) F (𝓝 0) := by
  simpa only [zero_mul] using ratescale18_comp hd.hasDerivAt hf ha

end Selection
