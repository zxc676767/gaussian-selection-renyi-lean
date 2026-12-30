import DualPrimitive
import VariationFace
import ScoreDeriv

/-! The separable upper probe has an exact diagonal second derivative.
No mixed derivatives of the joint maximum are needed. -/
noncomputable section
namespace Selection
variable {n : ℕ} {p : Fin n → ℝ}

def dualSum (p c ξ : Fin n → ℝ) (t : ℝ) :=
  ∑ i ∈ positiveSupport p, dualPrimitive p c (c i) (variationOffset c ξ t i)

@[simp] theorem dual_sum_zero (p c ξ : Fin n → ℝ) : dualSum p c ξ 0 = 0 := by
  simp [dualSum,dualPrimitive,variationOffset]

theorem dual_sum_deriv (hp : Law p) (c ξ : Fin n → ℝ) :
    ∃ D : ℝ → ℝ, (∀ t, HasDerivAt (dualSum p c ξ) (D t) t) ∧
      HasDerivAt D (∑ i ∈ positiveSupport p, deriv (gaussianJ p c) (c i) * (ξ i)^2) 0 := by
  let W := fun (i : Fin n) (t : ℝ) => variationOffset c ξ t i
  let G := fun (i : Fin n) (t : ℝ) => gaussianJ p c (W i t) * ξ i
  have hw (i : Fin n) (t : ℝ) : HasDerivAt (W i) (ξ i) t := by
    simpa only [W,variationOffset,one_mul] using
      ((hasDerivAt_id' t).mul_const (ξ i)).const_add (c i)
  refine ⟨fun t => ∑ i ∈ positiveSupport p, G i t, ?_, ?_⟩
  · intro t
    apply HasDerivAt.sum (A := fun i z => dualPrimitive p c (c i) (W i z))
    intro i _
    exact (dual_primitive_deriv hp c (c i) (W i t)).comp t (hw i t)
  apply HasDerivAt.sum (A := G)
  intro i _
  have h := ((gaussianJ_differentiable hp c (W i 0)).hasDerivAt.comp 0 (hw i 0)).mul_const (ξ i)
  simpa only [G,W,variationOffset,zero_mul,add_zero,Function.comp_def,sq,mul_assoc] using h

end Selection
