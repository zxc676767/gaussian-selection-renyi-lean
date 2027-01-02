import Orbit11Hit
import Mathlib.MeasureTheory.Integral.IntervalIntegral

/-! Transfer interval integrability and the integral using equality on the open interval only. -/
noncomputable section
open Real Set Filter
open scoped Topology
namespace Selection

variable {n k l m : ℕ} {α h u d : ℝ}

open MeasureTheory

variable {F : ℝ → ℝ} {a b c x y : ℝ}

def rootmass18On (f : ℝ → ℝ) (a b w : ℝ) : Prop :=
  IntervalIntegrable f volume a b ∧ (∫ x in a..b, f x) = w

theorem rootmass18_congr {f g : ℝ → ℝ} {w : ℝ} (hab : a ≤ b)
    (he : EqOn f g (Ioo a b)) (hf : rootmass18On f a b w) :
    rootmass18On g a b w := by
  obtain ⟨hi,hw⟩ := hf
  rw [intervalIntegrable_iff_integrableOn_Ioo_of_le hab] at hi
  refine ⟨(intervalIntegrable_iff_integrableOn_Ioo_of_le hab).mpr
    (hi.congr_fun he measurableSet_Ioo),?_⟩
  rw [← hw,intervalIntegral.integral_of_le hab,intervalIntegral.integral_of_le hab,
    integral_Ioc_eq_integral_Ioo,integral_Ioc_eq_integral_Ioo]
  exact setIntegral_congr_fun measurableSet_Ioo he.symm

theorem rootmass18_add {f : ℝ → ℝ} {v w : ℝ}
    (hl : rootmass18On f a c v) (hr : rootmass18On f c b w) :
    rootmass18On f a b (v+w) := by
  refine ⟨hl.1.trans hr.1,?_⟩
  rw [← intervalIntegral.integral_add_adjacent_intervals hl.1 hr.1,hl.2,hr.2]

end Selection
