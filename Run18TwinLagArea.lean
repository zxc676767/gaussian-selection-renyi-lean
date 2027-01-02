import Run18TwinDeficitResult
import Run18TwinReadSide

/-! The true deficit integral is zero exactly when the indicated support wins almost everywhere on the lag interval. -/
noncomputable section
open Real Set Filter
open scoped Topology
namespace Selection

variable {n k l m : ℕ} {α h u d : ℝ}

open MeasureTheory
variable {x y a b : ℝ} {i j r : ℕ} {s : Set ℝ}
variable {right : Bool} [NeZero n]

def twinlag18Area (right : Bool) (n i : ℕ) (α h x : ℝ) :=
  ∫ t in Ioo (0:ℝ) x, twindeficit18D n i α (twinsides18At right h t)

theorem twinlag18_integrable (ha : 1 < α) (right : Bool) (i : ℕ) (h x : ℝ) :
    IntegrableOn (fun t => twindeficit18D n i α (twinsides18At right h t)) (Ioo (0:ℝ) x) := by
  have hu : Integrable (fun _ => (1:ℝ)) (volume.restrict (Ioo (0:ℝ) x)) :=
    integrableOn_const.mpr (Or.inr measure_Ioo_lt_top)
  apply hu.mono' (((twindeficit18_result (n:=n) ha i).comp
    (twinread18_cont right h).measurable).aestronglyMeasurable)
  filter_upwards with t
  have hb := twindeficit18_bounds (n:=n) ha i (twinsides18At right h t)
  rw [Real.norm_eq_abs,Function.comp_apply,abs_of_nonneg hb.1]
  exact hb.2

theorem twinlag18_zero (ha : 1 < α) (right : Bool) (i : ℕ) (h x : ℝ) :
    twinlag18Area right n i α h x = 0 ↔
      volume {t ∈ Ioo (0:ℝ) x | i ∉ Orbit11Supports false n α (twinsides18At right h t)} = 0 := by
  have hi := twinlag18_integrable (n:=n) ha right i h x
  have hn : 0 ≤ fun t => twindeficit18D n i α (twinsides18At right h t) :=
    fun t => (twindeficit18_bounds (n:=n) ha i _).1
  rw [twinlag18Area,integral_eq_zero_iff_of_nonneg hn hi]
  simp only [Filter.EventuallyEq,ae_restrict_iff' measurableSet_Ioo,Pi.zero_apply,
    twindeficit18_zero ha,ae_iff,_root_.not_imp]

end Selection
