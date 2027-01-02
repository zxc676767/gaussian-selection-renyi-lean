import Upper17Radial

/-! Equal probabilities force the derivative of the power sum to vanish along any differentiable path preserving total mass. -/
noncomputable section
open Real Set Filter
open scoped Topology
namespace Selection

variable {n k l m : ℕ} {α h u d : ℝ}

variable {p q r : ℝ → ℝ} {a b c : ℝ}

theorem scaleorigin18_cancel (ha : 1 < α)
    (hp : DifferentiableAt ℝ p 0) (hq : DifferentiableAt ℝ q 0) (hr : DifferentiableAt ℝ r 0)
    (he : (fun x => a*p x + b*q x + c*r x) = fun _ => (1:ℝ))
    (h₁ : q 0 = p 0) (h₂ : r 0 = p 0) :
    deriv (fun x => a*p x ^ α + b*q x ^ α + c*r x ^ α) 0 = 0 := by
  have hp' := hp.hasDerivAt
  have hq' := hq.hasDerivAt
  have hr' := hr.hasDerivAt
  have hsum := (((hp'.const_mul a).add (hq'.const_mul b)).add (hr'.const_mul c)).deriv
  rw [he,deriv_const] at hsum
  have hpow := (((hp'.rpow_const (p := α) (Or.inr ha.le)).const_mul a).add
    ((hq'.rpow_const (p := α) (Or.inr ha.le)).const_mul b)).add
    ((hr'.rpow_const (p := α) (Or.inr ha.le)).const_mul c)
  rw [hpow.deriv,h₁,h₂]
  linear_combination -α * (p 0)^(α-1) * hsum

end Selection
