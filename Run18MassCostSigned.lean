import Run18MassCostArea

/-! Reflection turns the second tail into the first without any unbounded change of variables. -/
noncomputable section
open Real Set Filter
open scoped Topology
namespace Selection

variable {n k l m : ℕ} {α h u d : ℝ}

open MeasureTheory ProbabilityTheory
variable {x y a b : ℝ} {f w : ℝ → ℝ}

theorem masscost18_signed (hf : Monotone f) (hc : Continuous f)
    (hw : ∀ x, HasDerivAt (fun y => w y + f y * y) (f x) x) (d : ℝ) :
    IntegrableOn (masscost18L f (f d)) (Ioi 0) ∧
      (∫ x in Ioi (0:ℝ), masscost18L f (f d) x) = w 0 - w d := by
  rcases le_total 0 d with hd|hd
  · exact masscost18_area hf hc hw hd
  let F : ℝ → ℝ := fun t => -f (-t)
  let W : ℝ → ℝ := fun t => w (-t)
  have hm : Monotone F := fun _ _ he => neg_le_neg (hf (neg_le_neg he))
  have ht : Continuous F := (hc.comp continuous_id.neg).neg
  have hd' (x : ℝ) : HasDerivAt (fun y => W y + F y * y) (F x) x := by
    simpa only [W,F,Function.comp_def,neg_mul,mul_neg,mul_one] using
      (hw (-x)).comp x (hasDerivAt_id' x).neg
  have he : masscost18L F (F (-d)) = masscost18L f (f d) := by
    funext x
    simp only [masscost18L,F,neg_neg,neg_sub_neg,add_comm]
  have H := masscost18_area hm ht hd' (neg_nonneg.mpr hd)
  rw [he,show W 0 = w 0 by simp [W],show W (-d) = w d by simp [W]] at H
  exact H

end Selection
