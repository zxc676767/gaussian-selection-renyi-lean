import Run18TwinDeficitBasic
import Run18TwinMeasureBasic

/-! The deficit is Borel measurable, including changes in feasibility and isolated ties. -/
noncomputable section
open Real Set Filter
open scoped Topology
namespace Selection

variable {n k l m : ℕ} {α h u d : ℝ}

open MeasureTheory
variable {x y a b : ℝ} {i j r : ℕ} {s : Set ℝ}
variable {right : Bool} [NeZero n]

theorem twindeficit18_cont (ha : 1 < α) (he : h ∉ twincells18E n α)
    (hh : 0 < h) (i : ℕ) : ContinuousAt (twindeficit18D n i α) h := by
  have hc : TwinOpen18Cell n h := by
    intro j hj e
    exact he (Or.inr ⟨j,Finset.mem_range.mpr (Nat.lt_succ_of_le hj),e.symm⟩)
  by_cases hs : List12Slot n h i
  · obtain ⟨hi,h₁,h₂⟩ := twinopen18_feasible hh hc hs
    have hu : h ∈ Ioo 0 (log n) :=
      ⟨hh,h₁.trans_le (Real.log_le_log (by positivity) (Nat.cast_le.mpr hs.2.1))⟩
    have hj := twinties18_win ha (twincells18_mem ha (Ioo_subset_Icc_self hu))
    have hv : ContinuousAt (fun t => min 1 (list12Cost α t i -
        list12Cost α t (twincells18J n α h))) h :=
      continuousAt_const.min ((twinopen18_cont ha hh hc hs).sub (twinopen18_cont ha hh hc hj.1))
    apply hv.congr
    filter_upwards [twincells18_local ha hu he,h₂] with t ht ht'
    have hw : twincells18J n α h ∈ Orbit11Supports false n α t := by simp [ht]
    rw [twindeficit18D,if_pos ht',(twinties18_win ha hw).value ha]
  apply (show ContinuousAt (fun _ : ℝ => (1:ℝ)) h from continuousAt_const).congr
  filter_upwards [twinopen18_absent hh hs] with t ht
  rw [twindeficit18D,if_neg ht]

theorem twindeficit18_result (ha : 1 < α) (i : ℕ) : Measurable (twindeficit18D n i α) := by
  apply measurable_of_isOpen
  intro U hu
  apply twinmeasure18_measurable ((twincells18_finite (n:=n) ha).insert 0)
  intro x hx he
  have hne : x ≠ 0 := fun h₀ => he (Or.inl h₀)
  rcases lt_or_gt_of_ne hne with hl|hl
  · have hz (t : ℝ) (ht : t < 0) : twindeficit18D n i α t = 1 := by
      rw [twindeficit18D,if_neg]
      intro hs
      have hlog : 0 ≤ log (i:ℝ) :=
        Real.log_nonneg (by exact_mod_cast (show 1 ≤ i from hs.1))
      rcases hs.2.2 with heq|hp
      · exact (not_le.mpr ht) (heq.symm ▸ hlog)
      exact (not_le.mpr ht) hp.1.le
    filter_upwards [Iio_mem_nhds hl] with t ht
    rw [mem_preimage,hz t ht,← hz x hl]
    exact hx
  exact (twindeficit18_cont ha (fun h' => he (Or.inr h')) hl i).eventually
    (hu.eventually_mem hx)

end Selection
