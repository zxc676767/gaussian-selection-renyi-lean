import Run18OrderHitVolume
import Run18OrderHitCompact

/-! The area in the positive-measure test is precisely the iterated real integral in the manuscript. -/
noncomputable section
open Real Set Filter
open scoped Topology
namespace Selection

variable {n k l m : ℕ} {α h u d : ℝ}

open MeasureTheory
variable {x y a b c s t : ℝ} {i j r : ℕ} {E : Set (ℕ × ℕ)}
variable [NeZero n]

def orderhit18Double (n : ℕ) (E : Set (ℕ × ℕ)) (a c : ℝ) :=
  ∫ x in Ioo 0 (log n), ∫ y in Ioo x (log n),
    (orderhit18Region n E a c).indicator (fun _ => (1:ℝ)) (x,y)

theorem orderhit18_integral (ha : 0 < a) (E : Set (ℕ × ℕ)) (c : ℝ) :
    orderhit18Double n E a c = orderhit18A n E a c := by
  have hm := orderhit18_meas (n:=n) ha E c
  let f := (orderhit18Region n E a c).indicator (fun _ => (1:ℝ))
  have hi : Integrable f volume := (integrable_indicator_iff hm).mpr
    (integrableOn_const.mpr (Or.inr (orderhit18_finite n E a c)))
  have hv : orderhit18A n E a c = ∫ x, ∫ y, f (x,y) := by
    rw [orderhit18A,← integral_indicator_one hm]
    exact integral_prod f hi
  rw [hv,orderhit18Double]
  have he (x : ℝ) : (∫ y in Ioo x (log n), f (x,y)) = ∫ y, f (x,y) := by
    apply setIntegral_eq_integral_of_forall_compl_eq_zero
    intro y hy
    exact indicator_of_not_mem (show (x,y) ∉ orderhit18Region n E a c from fun h =>
      hy ⟨h.1.2.1,h.1.2.2⟩) _
  change (∫ x in Ioo 0 (log n), ∫ y in Ioo x (log n), f (x,y)) = _
  simp_rw [he]
  apply setIntegral_eq_integral_of_forall_compl_eq_zero
  intro x hx
  apply integral_eq_zero_of_ae
  filter_upwards with y
  exact indicator_of_not_mem (show (x,y) ∉ orderhit18Region n E a c from fun h =>
    hx (orderhit18_subset h).1) _

end Selection
