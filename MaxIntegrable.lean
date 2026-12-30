import MaxCDF
import MillsConclusion

/-! Integrability of a shifted Gaussian maximum on a nonempty face
and an affine bound on the reverse normal hazard. -/
noncomputable section
open MeasureTheory
namespace Selection

theorem supportMax_integrable {n : ℕ} {p : Fin n → ℝ} (hp : Law p) (v : Fin n → ℝ) :
    Integrable (supportMax hp v) (gaussianSpace n) := by
  let F : Fin n → (Fin n → ℝ) → ℝ := fun j x => x j + v j
  have hS := Finset.card_pos.mp (support_pos hp)
  have h : Integrable ((positiveSupport p).sup' hS F) (gaussianSpace n) :=
    Finset.sup'_induction hS F (p := fun f => Integrable f (gaussianSpace n))
      (fun _ hf _ hg => hf.sup hg)
      (fun j _ => ((canonical_scores n).1 j).add (integrable_const _))
  have he : (positiveSupport p).sup' hS F = supportMax hp v :=
    funext fun x => Finset.sup'_apply hS F x
  exact he ▸ h

/-- The two derivative bounds give monotonicity of x + ω(x) and of -ω(x). -/
theorem gaussianOmega_affine_bound (x : ℝ) : gaussianOmega x ≤ gaussianOmega 0 + |x| := by
  rcases le_total x 0 with hx | hx
  · have h := millsL_strict.monotone hx
    unfold millsL at h
    rw [abs_of_nonpos hx]
    linarith
  exact (gaussianOmega_strictAnti.antitone hx).trans (le_add_of_nonneg_right (abs_nonneg x))

end Selection
