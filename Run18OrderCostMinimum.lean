import Run18OrderCostTrack
import Run18TwinDeficitResult

/-! For fixed entropy the minimum over its order-independent finite set of admissible sizes is continuous, including at ties. -/
noncomputable section
open Real Set Filter
open scoped Topology
namespace Selection

variable {n k l m : ℕ} {α h u d : ℝ}

open MeasureTheory
variable {x y a b : ℝ} {i j : ℕ} {f : ℝ → ℝ}

variable [NeZero n]

theorem ordercost18_minimum (ha : 1 < α) (hh : h ∈ Icc 0 (log n)) :
    ContinuousAt (fun t => orbit11Answer false n t h) α := by
  have hw := twinties18_win ha (twincells18_mem (n:=n) ha hh)
  apply tendsto_order.mpr
  constructor
  · intro x hx
    have ht : ∀ᶠ t in 𝓝 α, ∀ j : Fin (n+1),
        List12Slot n h j.val → x < list12Cost t h j.val := by
      apply eventually_all.mpr
      intro j
      by_cases hj : List12Slot n h j.val
      · have hl : x < list12Cost α h j.val := hx.trans_le (hj.bound ha)
        filter_upwards [(ordercost18_slot ha hj).tendsto.eventually
          (Ioi_mem_nhds hl)] with _ hu _
        exact hu
      exact Eventually.of_forall fun _ he => (hj he).elim
    filter_upwards [Ioi_mem_nhds ha,ht] with t h₁ h₂
    have h₃ := twinties18_win (mem_Ioi.mp h₁) (twincells18_mem (n:=n) (mem_Ioi.mp h₁) hh)
    exact (h₂ ⟨_,Nat.lt_succ_of_le h₃.1.2.1⟩ h₃.1).trans_eq (h₃.value h₁)
  intro y hy
  have hl := (hw.value ha).trans_lt hy
  filter_upwards [Ioi_mem_nhds ha,(ordercost18_slot ha hw.1).tendsto.eventually
    (Iio_mem_nhds hl)] with t ht hu
  exact (hw.1.bound ht).trans_lt hu

end Selection
