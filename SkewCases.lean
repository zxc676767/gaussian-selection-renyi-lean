import Mathlib.Analysis.SpecialFunctions.ExpDeriv
import Mathlib.MeasureTheory.Measure.Lebesgue.Integral
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity

noncomputable section
open Set MeasureTheory Real Filter
open scoped Topology
namespace Selection

theorem skew_even_compare {G : ℝ → ℝ} (hG : Continuous G) (he : ∀ x, G (-x) = G x)
    (hi : StrictMonoOn G (Ioi 0)) {m : ℝ} (hm : 0 < m) (z : ℝ) (hz : 0 < z) :
    G (m-z) < G (m+z) := by
  have hp : 0 < m+z := by linarith
  have hlt : |m-z| < m+z := abs_lt.mpr (by constructor <;> linarith)
  have habs : G |m-z| = G (m-z) := by
    rcases le_total 0 (m-z) with h|h
    · rw [abs_of_nonneg h]
    rw [abs_of_nonpos h, he]
  rw [← habs]
  rcases (abs_nonneg (m-z)).eq_or_lt with h|h
  · rw [← h]
    have hmid : 0 < (m+z)/2 := by linarith
    refine lt_of_le_of_lt ?_ (hi hmid hp (by linarith))
    have hlim : Tendsto G (𝓝[>] (0:ℝ)) (𝓝 (G 0)) :=
      (hG.continuousAt (x := 0)).continuousWithinAt
    apply le_of_tendsto hlim
    filter_upwards [self_mem_nhdsWithin, mem_nhdsWithin_of_mem_nhds (gt_mem_nhds hmid)]
      with x hx hx'
    exact (hi hx hmid hx').le
  exact hi h hp hlt

theorem skew_even_compare_rev {G : ℝ → ℝ} (hG : Continuous G) (he : ∀ x, G (-x) = G x)
    (hi : StrictAntiOn G (Ioi 0)) {m : ℝ} (hm : 0 < m) (z : ℝ) (hz : 0 < z) :
    G (m+z) < G (m-z) := by
  have h := skew_even_compare (G := fun t => -G t) hG.neg (fun t => congrArg Neg.neg (he t))
    (fun _ hx _ hy hxy => neg_lt_neg (hi hx hy hxy)) hm z hz
  exact neg_lt_neg_iff.mp h

/-- The conventional density, raw third absolute moment and mean assumptions.
Only twice differentiability of the potential is used in the global cases. -/
structure SkewLaw (f V : ℝ → ℝ) (m : ℝ) : Prop where
  potential : Differentiable ℝ V
  second : Differentiable ℝ (deriv V)
  density : ∃ C : ℝ, 0 < C ∧ ∀ x, f x = C * exp (-V x)
  mass : (∫ x, f x) = 1
  mean : (∫ x, x * f x) = m
  moment : Integrable (fun x => |x|^3 * f x)

variable {f V : ℝ → ℝ} {m : ℝ}

theorem SkewLaw.int (h : SkewLaw f V m) : Integrable f :=
  .of_integral_ne_zero (by rw [h.mass]; norm_num)

theorem SkewLaw.pos (h : SkewLaw f V m) (x : ℝ) : 0 < f x := by
  obtain ⟨C,hC,hf⟩ := h.density
  rw [hf]
  exact mul_pos hC (exp_pos _)

theorem SkewLaw.cont (h : SkewLaw f V m) : Continuous f := by
  obtain ⟨C,_,hf⟩ := h.density
  rw [funext hf]
  exact continuous_const.mul (Real.continuous_exp.comp h.potential.continuous.neg)

theorem SkewLaw.centered (h : SkewLaw f V m) (h₁ : Integrable (fun x => x * f x)) :
    Integrable (fun x => (x-m)^1 * f x) ∧ (∫ x, (x-m)^1 * f x) = 0 := by
  simp only [pow_one, sub_mul]
  have hi := h.int.const_mul m
  refine ⟨h₁.sub hi, ?_⟩
  rw [integral_sub h₁ hi, h.mean, integral_mul_left, h.mass, mul_one, sub_self]

end Selection
