import Run18OrderAreaKernel

/-! A zero integral of the actual deficit is equivalent to winning almost everywhere on the interval. -/
noncomputable section
open Real Set Filter
open scoped Topology
namespace Selection

variable {n k l m : ℕ} {α h u d : ℝ}

open MeasureTheory
variable {x y a b : ℝ} {i j : ℕ} {f : ℝ → ℝ}
variable {s t u' v : ℝ} {ι : Type*} {F : Filter ι} {B X Y : ι → ℝ}

variable [NeZero n]

theorem orderarea18_nonneg (hb : 0 < b) (i : ℕ) (x y : ℝ) :
    0 ≤ orderarea18I n i b x y :=
  integral_nonneg (fun t => (orderarea18_bounds (n:=n) hb i x y t).1)

theorem orderarea18_zero (hb : 0 < b) (hx : 0 ≤ x) (hy : y ≤ log n) (i : ℕ) :
    orderarea18I n i b x y = 0 ↔
      ∀ᵐ t ∂(volume.restrict (Ioo x y)), i ∈ Orbit11Supports false n (1+b) t := by
  have ha := lt_add_of_pos_right 1 hb
  have hu : Integrable (fun _ => (1:ℝ)) (volume.restrict (Ioo x y)) :=
    integrableOn_const.mpr (Or.inr measure_Ioo_lt_top)
  have hi : IntegrableOn (twindeficit18D n i (1+b)) (Ioo x y) := by
    apply hu.mono' (twindeficit18_result (n:=n) ha i).aestronglyMeasurable
    filter_upwards with t
    have he := twindeficit18_bounds (n:=n) ha i t
    rw [Real.norm_eq_abs,abs_of_nonneg he.1]
    exact he.2
  have hn : 0 ≤ twindeficit18D n i (1+b) := fun t => (twindeficit18_bounds (n:=n) ha i t).1
  rw [orderarea18_eq hx hy,integral_eq_zero_iff_of_nonneg hn hi]
  simp only [Filter.EventuallyEq,Pi.zero_apply,twindeficit18_zero ha]

end Selection
