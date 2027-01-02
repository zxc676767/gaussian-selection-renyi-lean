import Run18OrderMinZero
import Run18OrderAggregateResult

/-! The area exactly as written with nested minima and its equivalence to an actual transition in the interval. -/
noncomputable section
open Real Set Filter
open scoped Topology
namespace Selection

variable {n k l m : ℕ} {α h u d : ℝ}

open MeasureTheory
variable {x y a b c s t : ℝ} {i j r D : ℕ} {E : Set (ℕ × ℕ)}
variable [NeZero n]
variable {p : ℝ × ℝ} {z : ℕ × ℕ}
open scoped Classical

def ordermin18Area (n : ℕ) (E : Set (ℕ × ℕ)) (a c : ℝ) :=
  ∫ x in Ioo 0 (log n), ∫ y in Ioo x (log n),
    if ordermin18M n E x y a c = 0 then (1:ℝ) else 0

theorem ordermin18_area (ha : 0 < a) (hc : a ≤ c) (E : Set (ℕ × ℕ)) :
    ordermin18Area n E a c = orderhit18Double n E a c := by
  apply setIntegral_congr_fun measurableSet_Ioo
  intro x hx
  apply setIntegral_congr_fun measurableSet_Ioo
  intro y hy
  simp only [indicator,ordermin18_zero ha hc hx.1 hy.1 hy.2]

theorem ordermin18_empty (ha : 0 < a) (hc : a ≤ c) (he : orderhit18Pairs n E = ∅) :
    ordermin18Area n E a c = 0 := by
  rw [ordermin18_area ha hc,orderhit18_integral ha,orderhit18A]
  simp [orderhit18Region,he]

theorem ordermin18_result (ha : 0 < a) (hc : a ≤ c) :
    0 < ordermin18Area n E a c ↔ ∃ b ∈ Icc a c, OrderHit18Transition n E b := by
  rw [ordermin18_area ha hc,orderhit18_result ha]

theorem ordermin18_all (c : ℝ) (E : Set (ℕ × ℕ)) :
    (∫ a in Ioo 0 c, ordermin18Area n E a c) = orderagg18Triple n E c :=
  setIntegral_congr_fun measurableSet_Ioo (fun _ ha => ordermin18_area ha.1 ha.2.le E)

end Selection
