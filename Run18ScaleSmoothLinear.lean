import Run18ScaleMixResult
import Run18ScaleJetBounds

/-! Analytic profiles with decaying first and second derivatives are closed under affine combinations. -/
noncomputable section
open Real Set Filter
open scoped Topology
namespace Selection

variable {n k l m : ℕ} {α h u d : ℝ}

open ProbabilityTheory MeasureTheory
variable {a b x t : ℝ}

variable {p q : ℝ → ℝ} {c : ℝ}

theorem scalesmooth18_const (c : ℝ) : ScaleSmooth18 (fun _ => c) := by
  refine ⟨fun _ => analyticAt_const, 0, le_rfl,?_⟩
  intro x _
  simp

theorem scalesmooth18_add (hp : ScaleSmooth18 p) (hq : ScaleSmooth18 q) :
    ScaleSmooth18 (fun x => p x + q x) := by
  obtain ⟨A,hA,ha⟩ := hp.tail
  obtain ⟨B,hB,hb⟩ := hq.tail
  refine ⟨fun x => (hp.reg x).add (hq.reg x), A+B, add_nonneg hA hB,?_⟩
  have h : deriv (fun x => p x + q x) = fun x => deriv p x + deriv q x := by
    funext x
    exact (((hp.reg x).differentiableAt.hasDerivAt).add
      (hq.reg x).differentiableAt.hasDerivAt).deriv
  intro x hx
  have h' := ((phaselog18_deriv (hp.reg x)).differentiableAt.hasDerivAt.add
      (phaselog18_deriv (hq.reg x)).differentiableAt.hasDerivAt).deriv
  rw [h,h']
  exact ⟨scalejet18_add (ha x hx).1 (hb x hx).1 (by positivity),
    scalejet18_add (ha x hx).2 (hb x hx).2 (by positivity)⟩

theorem scalesmooth18_mul (c : ℝ) (hp : ScaleSmooth18 p) :
    ScaleSmooth18 (fun x => c * p x) := by
  obtain ⟨A,hA,ha⟩ := hp.tail
  refine ⟨fun x => analyticAt_const.mul (hp.reg x), |c| * A, by positivity,?_⟩
  have h : deriv (fun x => c * p x) = fun x => c * deriv p x := by
    funext x
    exact ((hp.reg x).differentiableAt.hasDerivAt.const_mul c).deriv
  intro x hx
  have h' := ((phaselog18_deriv (hp.reg x)).differentiableAt.hasDerivAt.const_mul c).deriv
  rw [h,h',abs_mul,abs_mul,mul_left_comm (x^6),mul_left_comm (x^6)]
  exact ⟨mul_le_mul_of_nonneg_left (ha x hx).1 (abs_nonneg _),
    mul_le_mul_of_nonneg_left (ha x hx).2 (abs_nonneg _)⟩

end Selection
