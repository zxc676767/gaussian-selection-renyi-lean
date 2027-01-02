import Run18TwinSecantResult

/-! The nonnegative positive-part loss vanishes off a bounded interval for positive offsets. Its area is the drop in reward. -/
noncomputable section
open Real Set Filter
open scoped Topology
namespace Selection

variable {n k l m : ℕ} {α h u d : ℝ}

open MeasureTheory ProbabilityTheory
variable {x y a b : ℝ} {f w : ℝ → ℝ}

def masscost18L (f : ℝ → ℝ) (a x : ℝ) :=
  max (a - f x) 0 + max (f (-x) - a) 0

theorem masscost18_area (hf : Monotone f) (hc : Continuous f)
    (hw : ∀ x, HasDerivAt (fun y => w y + f y * y) (f x) x) (hd : 0 ≤ d) :
    IntegrableOn (masscost18L f (f d)) (Ioi 0) ∧
      (∫ x in Ioi (0:ℝ), masscost18L f (f d) x) = w 0 - w d := by
  let g := fun x => f d - f x
  have hg : Continuous g := continuous_const.sub hc
  have hi : IntervalIntegrable g volume 0 d := hg.intervalIntegrable 0 d
  have hk : Integrable ((Ioc 0 d).indicator g) :=
    (integrable_indicator_iff measurableSet_Ioc).mpr
      ((intervalIntegrable_iff_integrableOn_Ioc_of_le hd).mp hi)
  have he : EqOn (masscost18L f (f d)) ((Ioc 0 d).indicator g) (Ioi 0) := by
    intro x hx
    have hn := hf ((neg_nonpos.mpr (mem_Ioi.mp hx).le).trans hd)
    rw [masscost18L,max_eq_right (sub_nonpos.mpr hn),add_zero]
    rcases le_or_gt x d with h|h
    · rw [indicator_of_mem (show x ∈ Ioc 0 d from ⟨hx,h⟩),max_eq_left (sub_nonneg.mpr (hf h))]
    rw [indicator_of_not_mem (show x ∉ Ioc 0 d from fun t => h.not_le t.2),
      max_eq_right (sub_nonpos.mpr (hf h.le))]
  have hp (x : ℝ) : HasDerivAt (fun t => f d * t - (w t + f t * t)) (g x) x := by
    simpa only [g,mul_one] using ((hasDerivAt_id' x).const_mul (f d)).sub (hw x)
  refine ⟨(integrableOn_congr_fun he measurableSet_Ioi).mpr hk.integrableOn,?_⟩
  rw [setIntegral_congr_fun measurableSet_Ioi he,setIntegral_indicator measurableSet_Ioc,
    inter_eq_self_of_subset_right (show Ioc 0 d ⊆ Ioi (0:ℝ) from fun _ h => h.1),
    ← intervalIntegral.integral_of_le hd,
    intervalIntegral.integral_eq_sub_of_hasDerivAt (fun x _ => hp x) hi]
  ring

end Selection
