import Triad11Orbit

noncomputable section
open Real Set Filter
open scoped Topology
namespace Selection

open MeasureTheory

/-- A common scalar exponential factor separates the evaluation displacement
from the two price gaps. The remaining weight is nonnegative. -/
def Triad11Laplace (F : ℝ → ℝ) : Prop :=
  ∃ w : Triad11Vec → ℝ, (∀ x, 0 ≤ w x) ∧
    ∀ s, Integrable (fun x => exp (-triad11Sum x*s)*w x) ∧
      (∫ x, exp (-triad11Sum x*s)*w x) = exp (3*s^2/2)*F s

def Triad11Observe (f : ℝ → ℝ) (v : Triad11Vec) (s : ℝ) :=
  ∫ x, f (supportMax triad11N v x-s) ∂gaussianSpace 3

def triad11Residual (a b c : ℝ) (f : ℝ → ℝ) (s : ℝ) :=
  triad11Avg a b c (fun v => Triad11Observe f v s) -
    triad11Scale a b c * Triad11Observe f 0 s

theorem triad11_laplace {a b c : ℝ} (hz : a+b+c = 0) {f : ℝ → ℝ}
    (hf : ∀ z, 0 ≤ f z)
    (hi : ∀ (v : Triad11Vec) (s : ℝ),
      Integrable (fun x => f (supportMax triad11N v x-s)) (gaussianSpace 3)) :
    Triad11Laplace (triad11Residual a b c f) := by
  let w := fun x => triad11Excess a b c x * triad11Density x * f (triad11Max x)
  refine ⟨w,fun x => mul_nonneg (mul_nonneg (triad11_excess_nonneg hz x)
    (triad11_density_pos _)) (hf _),?_⟩
  intro s
  let g := fun v => triad11Readout f v s
  let G := fun x => triad11Avg a b c (fun v => g v x) - triad11Scale a b c * g 0 x
  have h1 (x : Triad11Vec) : G x =
      triad11Excess a b c x * triad11Density (x+triad11Shift 0 s) * f (triad11Max x) := by
    rw [← triad11_average_factor hz]
    unfold G g triad11Avg triad11Readout
    ring
  have h2 : (fun x => exp (-triad11Sum x*s)*w x) = fun x => exp (3*s^2/2)*G x := by
    funext x
    rw [h1]
    unfold w
    linear_combination -(triad11Excess a b c x * f (triad11Max x)) * triad11_shift_zero x s
  rw [h2]
  have hk (v) : Integrable (g v) := triad11_readout_int (hi v s)
  have he (v) : (∫ x, g v x) = Triad11Observe f v s := (triad11_readout f v s).symm
  have hu := ((hk ![a,b,c]).add'' (hk ![b,c,a])).add'' (hk ![c,a,b])
  have hv := (hk 0).const_mul (triad11Scale a b c)
  have hr : Integrable G := (hu.div_const 3).sub' hv
  refine ⟨hr.const_mul _,?_⟩
  dsimp only [G,triad11Residual,triad11Avg]
  rw [integral_mul_left,integral_sub (hu.div_const 3) hv,integral_div,integral_mul_left,
    integral_add ((hk ![a,b,c]).add'' (hk ![b,c,a])) (hk ![c,a,b]),
    integral_add (hk ![a,b,c]) (hk ![b,c,a]),he,he,he,he]

theorem triad11_reference {f : ℝ → ℝ} (hf : ∀ z, 0 ≤ f z)
    (hi : ∀ s, Integrable (fun x => f (supportMax triad11N 0 x-s)) (gaussianSpace 3)) :
    Triad11Laplace (Triad11Observe f 0) := by
  refine ⟨fun x => triad11Density x * f (triad11Max x),fun x =>
    mul_nonneg (triad11_density_pos _) (hf _),?_⟩
  intro s
  have he : (fun x => exp (-triad11Sum x*s)*(triad11Density x * f (triad11Max x))) =
      fun x => exp (3*s^2/2)*triad11Readout f 0 s x := by
    ext x
    rw [← mul_assoc,← triad11_shift_zero,mul_assoc]
    rfl
  rw [he,Triad11Observe,triad11_readout,integral_mul_left]
  exact ⟨(triad11_readout_int (hi s)).const_mul _,rfl⟩

end Selection
