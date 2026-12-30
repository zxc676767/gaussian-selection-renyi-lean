import Act9Power
import Pg9Variation

/-! Low-score densities in a form closed under pointwise convergence.
The value at the possible lower endpoint plays no role in the shape constraint. -/
noncomputable section
open Set Real MeasureTheory ProbabilityTheory Filter
open scoped Topology
namespace Selection

def cap10Int (x : ℝ) (p g : ℝ → ℝ) := ∫ t, osc9Density x p t * g t

def cap10M (x : ℝ) (p : ℝ → ℝ) := cap10Int x p millsL

def cap10D (x : ℝ) (p : ℝ → ℝ) :=
  osc9D (cap10M x p) (cap10Int x p millsQ) (cap10Int x p wr9R)

def Cap10Bend (x : ℝ) (p : ℝ → ℝ) : Prop :=
  ∀ a b c : ℝ, a < b → b < c → (∃ u < a, 0 < p u) →
    (log (p c) - log (p b)) * (osc9Z x b - osc9Z x a) ≤
    (log (p b) - log (p a)) * (osc9Z x c - osc9Z x b)

structure Cap10Law (x : ℝ) (p : ℝ → ℝ) : Prop where
  offset : 0 ≤ x
  mono : Monotone p
  nn : ∀ t, 0 ≤ p t
  bend : Cap10Bend x p
  mass : (∫ t, osc9Density x p t) = 1
  cap : cap10M x p ≤ 5

theorem cap10_meas (x : ℝ) {p : ℝ → ℝ} (hp : Monotone p) :
    Measurable (osc9Density x p) := by
  have hz : Continuous gaussianPhi := continuous_iff_continuousAt.mpr
    fun t => (gaussianPhi_deriv t).continuousAt
  exact (pg9_w.1.mul (hz.comp (continuous_id.sub continuous_const))).measurable.mul hp.measurable

theorem cap10_nn (x : ℝ) {p : ℝ → ℝ} (hn : ∀ t, 0 ≤ p t) (t : ℝ) :
    0 ≤ osc9Density x p t :=
  mul_nonneg (mul_pos (gaussianOmega_pos _) (gaussianPhi_pos _)).le (hn _)

theorem cap10_convert (x : ℝ) {p : ℝ → ℝ} (hp : Monotone p) (hn : ∀ t, 0 ≤ p t)
    (g : ℝ → ℝ) :
    (∫ t, g t ∂osc9Measure x p) = cap10Int x p g := by
  rw [osc9Measure,integral_withDensity_eq_integral_smul (cap10_meas x hp).real_toNNReal]
  apply integral_congr_ae
  filter_upwards with t
  rw [NNReal.smul_def,smul_eq_mul,Real.coe_toNNReal _ (cap10_nn x hn t)]

theorem cap10_mass (x : ℝ) {p : ℝ → ℝ} (hp : Monotone p) (hn : ∀ t, 0 ≤ p t)
    [IsProbabilityMeasure (osc9Measure x p)] : (∫ t, osc9Density x p t) = 1 := by
  simpa [cap10Int] using (cap10_convert x hp hn (fun _ => 1)).symm

theorem cap10_int {x : ℝ} (hx : 0 ≤ x) {p : ℝ → ℝ} (hp : Monotone p)
    (hn : ∀ t, 0 ≤ p t) (hb : BddAbove (range p)) {g : ℝ → ℝ} (hg : Pg9 g) :
    Integrable (fun t => osc9Density x p t*g t) := by
  have h := (integrable_withDensity_iff_integrable_smul
    (cap10_meas x hp).real_toNNReal).mp (hg.integral hx hp hn hb)
  apply h.congr
  filter_upwards with t
  rw [NNReal.smul_def,smul_eq_mul,Real.coe_toNNReal _ (cap10_nn x hn t)]

end Selection
