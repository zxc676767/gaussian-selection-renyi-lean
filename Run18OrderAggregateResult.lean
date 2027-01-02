import Run18OrderAggregatePositive
import Run18OrderHitResult

/-! The all-orders integral up to an arbitrary cutoff detects a transition even if the only witnessing increment is the upper endpoint. -/
noncomputable section
open Real Set Filter
open scoped Topology
namespace Selection

variable {n k l m : ℕ} {α h u d : ℝ}

open MeasureTheory
variable {x y a b c s t : ℝ} {i j r : ℕ} {E : Set (ℕ × ℕ)}
variable [NeZero n]

def orderagg18Triple (n : ℕ) (E : Set (ℕ × ℕ)) (c : ℝ) :=
  ∫ q in Ioo 0 c, orderhit18Double n E q c

theorem orderagg18_eq (n : ℕ) [NeZero n] (E : Set (ℕ × ℕ)) (c : ℝ) :
    orderagg18Triple n E c = orderagg18A n E c :=
  setIntegral_congr_fun measurableSet_Ioo (fun _ hq => orderhit18_integral hq.1 E c)

theorem orderagg18_result (c : ℝ) :
    0 < orderagg18Triple n E c ↔ ∃ b ∈ Ioc 0 c, OrderHit18Transition n E b := by
  rw [orderagg18_eq,orderagg18_positive]

end Selection
