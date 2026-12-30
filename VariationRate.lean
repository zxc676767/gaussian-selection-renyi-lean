import Mathlib.Analysis.SpecialFunctions.Pow.Deriv
import Mathlib.Analysis.Calculus.Deriv.Slope
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith

/-! A C¹ feasible path suffices at a stationary point. In the linearized
price residual the velocity is multiplied by a factor vanishing at zero. -/
noncomputable section
open Real Filter
open scoped Topology
namespace Selection

theorem variation_zero_product {f u : ℝ → ℝ} {z : ℝ}
    (hf : HasDerivAt f z 0) (hz : f 0 = 0) (hu : ContinuousAt u 0) :
    HasDerivAt (fun t => f t*u t) (z*u 0) 0 := by
  rw [hasDerivAt_iff_tendsto_slope_zero] at hf ⊢
  have ht : Tendsto u (𝓝[≠] (0:ℝ)) (𝓝 (u 0)) := hu.continuousWithinAt
  simpa only [smul_eq_mul, zero_add, hz, zero_mul, sub_zero,mul_assoc] using hf.mul ht

def variationTerm (α T η c ξ : ℝ) (u : ℝ → ℝ) (t : ℝ) :=
  T/α * (u t)^α + (η - c - t*ξ)*u t

def variationRate (α T η c ξ : ℝ) (u w : ℝ → ℝ) (t : ℝ) :=
  (T*(u t)^(α-1) + η - c - t*ξ)*w t - ξ*u t

theorem variationTerm_derivative {α t : ℝ} (T η c ξ : ℝ) {u w : ℝ → ℝ}
    (ha : 1 < α) (hp : 0 < u t) (hd : HasDerivAt u (w t) t) :
    HasDerivAt (variationTerm α T η c ξ u) (variationRate α T η c ξ u w t) t := by
  have hn : α ≠ 0 := by linarith
  convert ((hd.rpow_const (p := α) (Or.inl hp.ne')).const_mul (T/α)).add
    ((((hasDerivAt_id' t).mul_const ξ).const_sub (η-c)).mul hd) using 1
  unfold variationRate
  field_simp
  ring

theorem variationRate_derivative {α T η c ξ : ℝ} {u w : ℝ → ℝ}
    (hp : 0 < u 0) (hd : HasDerivAt u (w 0) 0) (hc : ContinuousAt w 0)
    (hs : c = η + T*(u 0)^(α-1)) :
    HasDerivAt (variationRate α T η c ξ u w)
      (T*(α-1)*(u 0)^(α-1-1)*(w 0)^2 - 2*ξ*w 0) 0 := by
  have hf := ((((hd.rpow_const (p := α-1) (Or.inl hp.ne')).const_mul T).add_const η).sub_const c).sub
    ((hasDerivAt_id' (0:ℝ)).mul_const ξ)
  have he := variation_zero_product hf (by linarith) hc
  convert he.sub (hd.const_mul ξ) using 1
  ring

end Selection
