import MaxIntegrable
import MaxKernel
import WidthDual

/-! Integrate the difference of the two distribution functions as a
single signed kernel. Its absolute integral is controlled by the two
integrable support maxima. -/
noncomputable section
open MeasureTheory Set
namespace Selection

def dualStep (a b t : ℝ) : ℝ := (if a < t then 1 else 0) - (if b < t then 1 else 0)

theorem dualStep_ordered {a b : ℝ} (h : a ≤ b) :
    Integrable (dualStep a b) ∧ (∫ t, dualStep a b t) = b-a ∧
      (∫ t, ‖dualStep a b t‖) = ‖b-a‖ := by
  have he : dualStep a b = (Ioc a b).indicator (fun _ => (1:ℝ)) := by
    funext t
    by_cases ht : b < t
    · simp [dualStep, ht, h.trans_lt ht, indicator, not_le.mpr ht]
    simp [dualStep, ht, indicator, le_of_not_gt ht]
  have hi : IntegrableOn (fun _ => (1:ℝ)) (Ioc a b) :=
    integrableOn_const.mpr (.inr (by rw [Real.volume_Ioc]; exact ENNReal.ofReal_lt_top))
  have hn (t : ℝ) : ‖dualStep a b t‖ = dualStep a b t := by
    rw [he, Real.norm_eq_abs, abs_of_nonneg]
    exact indicator_nonneg (fun _ _ => zero_le_one) _
  have hv : (∫ t, dualStep a b t) = b-a := by
    rw [he, integral_indicator measurableSet_Ioc, setIntegral_const, smul_eq_mul,
      Real.volume_Ioc, ENNReal.toReal_ofReal (sub_nonneg.mpr h), mul_one]
  refine ⟨he.symm ▸ hi.integrable_indicator measurableSet_Ioc, hv, ?_⟩
  simp_rw [hn, hv, Real.norm_eq_abs, abs_of_nonneg (sub_nonneg.mpr h)]

theorem dualStep_integrals (a b : ℝ) :
    Integrable (dualStep a b) ∧ (∫ t, dualStep a b t) = b-a ∧
      (∫ t, ‖dualStep a b t‖) = ‖b-a‖ := by
  rcases le_total a b with h|h
  · exact dualStep_ordered h
  obtain ⟨hi,he,hn⟩ := dualStep_ordered h
  have hr : dualStep a b = fun t => -dualStep b a t := by
    funext t
    rw [dualStep, dualStep, neg_sub]
  rw [hr]
  refine ⟨hi.neg, ?_, ?_⟩
  · rw [integral_neg, he, neg_sub]
  simp_rw [norm_neg, hn, norm_sub_rev a b]

variable {n : ℕ} {p : Fin n → ℝ}

theorem dualStep_prod (hp : Law p) (c d : Fin n → ℝ) :
    Integrable (Function.uncurry (fun x =>
      dualStep (supportMax hp c x) (supportMax hp d x))) ((gaussianSpace n).prod volume) := by
  have hm (v : Fin n → ℝ) : Measurable (fun z : (Fin n → ℝ) × ℝ =>
      if supportMax hp v z.1 < z.2 then (1:ℝ) else 0) :=
    Measurable.ite (measurableSet_lt ((supportMax_meas hp v).comp measurable_fst)
      measurable_snd) measurable_const measurable_const
  apply (integrable_prod_iff ((hm c).sub (hm d)).aestronglyMeasurable).mpr
  constructor
  · filter_upwards with x
    exact (dualStep_integrals _ _).1
  apply ((supportMax_integrable hp d).sub (supportMax_integrable hp c)).norm.congr
  filter_upwards with x
  exact (dualStep_integrals (supportMax hp c x) (supportMax hp d x)).2.2.symm

theorem dualStep_cdf (hp : Law p) (c d : Fin n → ℝ) (t : ℝ) :
    (∫ x, dualStep (supportMax hp c x) (supportMax hp d x) t ∂gaussianSpace n) =
      gaussianK p c t - gaussianK p d t := by
  let f := fun (v x : Fin n → ℝ) => if supportMax hp v x < t then (1:ℝ) else 0
  have hI (v : Fin n → ℝ) : Integrable (f v) (gaussianSpace n) :=
    (integrable_const (1:ℝ)).indicator (measurableSet_lt (supportMax_meas hp v)
      (measurable_const (a := t)))
  have hE (v : Fin n → ℝ) : (∫ x, f v x ∂gaussianSpace n) = gaussianK p v t := by
    have he : f v = {x | supportMax hp v x < t}.indicator (fun _ => (1:ℝ)) := by
      funext x
      simp only [f, indicator, mem_setOf_eq]
    rw [he, integral_indicator (measurableSet_lt (supportMax_meas hp v) measurable_const),
      setIntegral_const, smul_eq_mul, mul_one, supportMax_cdf hp]
  change (∫ x, f c x - f d x ∂gaussianSpace n) = _
  rw [integral_sub (hI c) (hI d), hE, hE]

variable [NeZero n] {r : Fin n → Fin n}

theorem faceB_supportMax (hp : Law p) (hr : Active p r) (c : Fin n → ℝ) :
    faceB (gaussianSpace n) (fun i x => x i) r c =
      ∫ x, supportMax hp c x ∂gaussianSpace n := by
  unfold faceB surplus
  apply integral_congr_ae
  filter_upwards with x
  apply le_antisymm
  · apply topValue_le
    intro i
    exact Finset.le_sup' (fun j => x j + c j) (mem_positiveSupport.mpr (hr.1 i))
  apply Finset.sup'_le
  intro i hi
  have h := le_topValue (fun j => x (r j) + c (r j)) i
  rw [hr.2 i (mem_positiveSupport.mp hi)] at h
  exact h

theorem dual_cdf (hp : Law p) (hr : Active p r) (c d : Fin n → ℝ) :
    Integrable (fun t => gaussianK p c t - gaussianK p d t) ∧
      (∫ t, gaussianK p c t - gaussianK p d t) =
        faceB (gaussianSpace n) (fun i x => x i) r d -
        faceB (gaussianSpace n) (fun i x => x i) r c := by
  have hi := dualStep_prod hp c d
  constructor
  · apply hi.integral_prod_right.congr
    filter_upwards with t
    exact dualStep_cdf hp c d t
  have he := integral_integral_swap (f := fun x =>
    dualStep (supportMax hp c x) (supportMax hp d x)) hi
  simp_rw [dualStep_cdf hp c d, fun a b => (dualStep_integrals a b).2.1] at he
  rw [← he, integral_sub (supportMax_integrable hp d) (supportMax_integrable hp c),
    faceB_supportMax hp hr, faceB_supportMax hp hr]

end Selection
