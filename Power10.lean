import Power10Profile
import Power10Margin

/-! Truncated Gaussian powers with an initial negative log-derivative
at least one are excluded, uniformly over all real exponents k ≥ 1. -/
noncomputable section
open Real MeasureTheory Set Filter ProbabilityTheory
open scoped Topology
namespace Selection

theorem power10_margin {x : ℝ} (hx : 0 ≤ x) {p : ℝ → ℝ}
    (hp : Monotone p) (hb : BddAbove (range p)) (hn : ∀ t, 0 ≤ p t)
    [IsProbabilityMeasure (osc9Measure x p)]
    {m q r : ℝ} (he : ∫ t, millsL t ∂osc9Measure x p = m)
    (hg : ∫ t, millsQ t ∂osc9Measure x p = q)
    (hr : ∫ t, wr9R t ∂osc9Measure x p = r)
    (hm : m ≤ 6.3) {C k a : ℝ} (hC : 0 < C) (hk : 1 ≤ k)
    (hd : ∀ᵐ t : ℝ, osc9Density x p t =
      (Ioi a).indicator (fun v => C*gaussianOmega v*gaussianPhi (v-x)^k) t)
    (hc : 1 ≤ millsL a-k*gaussianOmega (a-x)) :
    m * osc9D m q r + 2*(m^2-q-3/5)^2 ≤ -(1/200) := by
  have h : Power10Law (osc9Measure x p) a (power10W x C k) :=
    power10_law hx hp hb hn hd
  exact h.uniform_margin (power10_slope hC.le (zero_le_one.trans hk) hc)
    he hg hr hm (power10_floor hx hk hc)

theorem power10_strict {x : ℝ} (hx : 0 ≤ x) {p : ℝ → ℝ}
    (hp : Monotone p) (hb : BddAbove (range p)) (hn : ∀ t, 0 ≤ p t)
    [IsProbabilityMeasure (osc9Measure x p)]
    {m q r : ℝ} (he : ∫ t, millsL t ∂osc9Measure x p = m)
    (hg : ∫ t, millsQ t ∂osc9Measure x p = q)
    (hr : ∫ t, wr9R t ∂osc9Measure x p = r)
    (hm : m ≤ 6.3) {C k a : ℝ} (hC : 0 < C) (hk : 1 ≤ k)
    (hd : ∀ᵐ t : ℝ, osc9Density x p t =
      (Ioi a).indicator (fun v => C*gaussianOmega v*gaussianPhi (v-x)^k) t)
    (hc : 1 ≤ millsL a-k*gaussianOmega (a-x)) :
    osc9D m q r < 0 := by
  have h : Power10Law (osc9Measure x p) a (power10W x C k) :=
    power10_law hx hp hb hn hd
  exact h.uniform_strict (power10_slope hC.le (zero_le_one.trans hk) hc)
    he hg hr hm (power10_floor hx hk hc)

end Selection
