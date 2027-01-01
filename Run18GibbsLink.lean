import Run18GibbsKernel
import Run18GibbsLinear
import Run18SteinIdentity

/-! Transfer the coordinate identity to a logit vector affine
in each Gaussian coordinate. -/
noncomputable section
open MeasureTheory ProbabilityTheory Real Set Filter
open scoped Topology
namespace Selection


def Gibbs18Slices {n m : ℕ} (X : (Fin m → ℝ) → Fin n → ℝ)
    (A : Fin n → Fin m → ℝ) (c : ℝ) : Prop :=
  ∀ (z : Fin m → ℝ) (l : Fin m) (i : Fin n),
    HasDerivAt (fun t => X (Function.update z l t) i) (c*A i l) (z l)

variable {n m : ℕ} [NeZero n] {A : Fin n → Fin m → ℝ}
  {X : (Fin m → ℝ) → Fin n → ℝ} {c : ℝ}

theorem gibbs18_link (hx : Continuous X) (hd : Gibbs18Slices X A c)
    (i : Fin n) (l : Fin m) :
    (∫ z, gibbs18W (X z) i * z l ∂gaussianSpace m) =
      c * ∫ z, gibbs18H (X z) (fun j => A j l) i ∂gaussianSpace m := by
  let v := fun j => A j l
  rw [← integral_mul_left]
  apply stein18_identity l (f := fun z => gibbs18W (X z) i)
    (g := fun z => c * gibbs18H (X z) v i) (B := 1) (C := |c| * (2 * ∑ j, |v j|))
    ((gibbs18_W i).comp hx) (continuous_const.mul ((gibbs18_H v i).comp hx))
    (fun z => gibbs18_unit _ _)
  · intro z
    rw [abs_mul]
    exact mul_le_mul_of_nonneg_left (gibbs18_bdd _ _ _) (abs_nonneg _)
  intro z
  have he := gibbs18_derive (x := fun t => X (Function.update z l t))
    (v := v) (c := c) (hd z l) i
  rw [Function.update_eq_self] at he
  exact he

theorem gibbs18_wint (hx : Continuous X) (i : Fin n) (l : Fin m) :
    Integrable (fun z => gibbs18W (X z) i * z l) (gaussianSpace m) := by
  haveI : NeZero m := ⟨(Nat.zero_lt_of_lt l.isLt).ne'⟩
  exact ((canonical_scores m).1 l).bdd_mul
    ((gibbs18_W i).comp hx).measurable.aestronglyMeasurable
    ⟨1,fun z => by simpa only [Real.norm_eq_abs] using gibbs18_unit (X z) i⟩

theorem gibbs18_hint (hx : Continuous X) (i : Fin n) (v : Fin n → ℝ) :
    Integrable (fun z => gibbs18H (X z) v i) (gaussianSpace m) :=
  stein18_int ((gibbs18_H v i).comp hx) (fun z => gibbs18_bdd (X z) v i)

end Selection
