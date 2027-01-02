import Run18OrderHitVolume

/-! The area function is integrable up to the open lower endpoint, even when no uniform lower bound for the increment is prescribed. -/
noncomputable section
open Real Set Filter
open scoped Topology
namespace Selection

variable {n k l m : ℕ} {α h u d : ℝ}

open MeasureTheory
variable {x y a b c s t : ℝ} {i j r : ℕ} {E : Set (ℕ × ℕ)}
variable [NeZero n]

def orderagg18A (n : ℕ) (E : Set (ℕ × ℕ)) (c : ℝ) :=
  ∫ q in Ioo 0 c, orderhit18A n E q c

omit [NeZero n] in
theorem orderagg18_nonneg (n : ℕ) (E : Set (ℕ × ℕ)) (q c : ℝ) :
    0 ≤ orderhit18A n E q c := ENNReal.toReal_nonneg

omit [NeZero n] in
theorem orderagg18_integrable (n : ℕ) (E : Set (ℕ × ℕ)) (c : ℝ) :
    IntegrableOn (fun q => orderhit18A n E q c) (Ioo 0 c) := by
  have hm := orderhit18_anti n E c
  have hi : Integrable (fun _ => orderhit18A n E 0 c) (volume.restrict (Ioo 0 c)) :=
    integrableOn_const.mpr (Or.inr measure_Ioo_lt_top)
  apply hi.mono' hm.measurable.aestronglyMeasurable
  filter_upwards [ae_restrict_mem measurableSet_Ioo] with q hq
  rw [Real.norm_eq_abs,abs_of_nonneg (orderagg18_nonneg n E q c)]
  exact hm hq.1.le

end Selection
