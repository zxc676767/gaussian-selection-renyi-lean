import Canonical
import Mathlib.MeasureTheory.Integral.Prod

/-! Disintegrate at an arbitrary coordinate of a finite Gaussian
product, with a formula that works even in dimension one. -/
noncomputable section
open MeasureTheory ProbabilityTheory Real Set Filter
open scoped Topology
namespace Selection


variable {m : ℕ}

def stein18Insert (i : Fin (m+1)) (x : Fin m → ℝ) (t : ℝ) : Fin (m+1) → ℝ :=
  Fin.insertNth (α := fun _ => ℝ) i t x

theorem stein18_here (i : Fin (m+1)) (x : Fin m → ℝ) (t : ℝ) :
    stein18Insert i x t i = t := Fin.insertNth_apply_same _ _ _

theorem stein18_update (i : Fin (m+1)) (x : Fin m → ℝ) (t s : ℝ) :
    Function.update (stein18Insert i x t) i s = stein18Insert i x s := by
  funext j
  revert j
  rw [i.forall_iff_succAbove]
  exact ⟨by simp [stein18_here],fun l => by simp [stein18Insert]⟩

theorem stein18_slice (i : Fin (m+1)) {f : (Fin (m+1) → ℝ) → ℝ}
    (hf : Integrable f (gaussianSpace (m+1))) :
    (∫ z, f z ∂gaussianSpace (m+1)) =
      ∫ x, ∫ t, f (stein18Insert i x t) ∂gaussianReal 0 1 ∂gaussianSpace m := by
  let e := (MeasurableEquiv.piFinSuccAbove (fun _ => ℝ) i).symm
  have he : MeasurePreserving e ((gaussianReal 0 1).prod (gaussianSpace m))
      (gaussianSpace (m+1)) :=
    (measurePreserving_piFinSuccAbove (fun _ => gaussianReal 0 1) i).symm
  have hi := (he.integrable_comp hf.aestronglyMeasurable).mpr hf
  exact (he.integral_comp' f).symm.trans (integral_prod_symm (f ∘ e) hi)

end Selection
