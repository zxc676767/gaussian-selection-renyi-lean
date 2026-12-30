import GaussianCurvature
import TriadThreshold

noncomputable section
open Real Set
namespace Selection

theorem short_power_second {J : ℝ → ℝ} (hpos : ∀ x, 0 < J x)
    (hJ : ∀ x, DifferentiableAt ℝ J x) {b z : ℝ}
    (h₂ : HasDerivAt (deriv J) b z) (β : ℝ) :
    HasDerivAt (deriv (fun x => J x ^ β))
      (β * J z ^ (β-1-1) * ((β-1) * (deriv J z)^2 + J z*b)) z := by
  have he : deriv (fun x => J x ^ β) = fun x => deriv J x * β * J x ^ (β-1) := by
    funext x
    exact ((hJ x).hasDerivAt.rpow_const (Or.inl (hpos x).ne')).deriv
  rw [he]
  have hd := (h₂.mul_const β).mul ((hJ z).hasDerivAt.rpow_const
    (p := β-1) (Or.inl (hpos z).ne'))
  convert hd using 1
  have hr : J z ^ (β-1) = J z ^ (β-1-1) * J z := by
    rw [← Real.rpow_add_one (hpos z).ne', sub_add_cancel]
  rw [hr]
  ring

theorem short_power_convex {J : ℝ → ℝ} (hpos : ∀ x, 0 < J x)
    (hJ : Differentiable ℝ J) (h₂ : Differentiable ℝ (deriv J))
    {a γ : ℝ} (hg : 0 < γ)
    (hq : ∀ x < a, ∀ k : ℝ, 0 < k^2 * J x + γ * deriv (deriv J) x - 2*k*deriv J x)
    {β : ℝ} (hb : 0 < β) (hc : γ*(1-β) ≤ 1) :
    StrictConvexOn ℝ (Iic a) (fun x => J x ^ β) := by
  apply strictConvexOn_of_deriv2_pos (convex_Iic _)
    (fun x _ => ((hJ x).hasDerivAt.rpow_const (Or.inl (hpos x).ne')).continuousAt.continuousWithinAt)
  intro x hx
  rw [interior_Iic, mem_Iio] at hx
  change 0 < deriv (deriv (fun x => J x ^ β)) x
  rw [(short_power_second hpos hJ (h₂ x).hasDerivAt β).deriv]
  apply mul_pos (mul_pos hb (rpow_pos_of_pos (hpos x) _))
  let k := deriv J x / J x
  have he : deriv J x = k * J x := (div_mul_cancel₀ _ (hpos x).ne').symm
  have h := hq x hx k
  rw [he] at h
  rw [he]
  apply pos_of_mul_pos_left _ hg.le
  linarith [mul_pos h (hpos x),mul_le_mul_of_nonneg_right hc (sq_nonneg (k * J x))]

end Selection
