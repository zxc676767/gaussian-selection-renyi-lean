import Run18TwinJumpIndex
import Run18TwinReadSide

/-! One-sided support windows give the same index at each interior point of the window. -/
noncomputable section
open Real Set Filter
open scoped Topology
namespace Selection

variable {n k l m : ℕ} {α h u d : ℝ}

open MeasureTheory
variable {x y a b : ℝ} {i j r : ℕ} {s : Set ℝ}
variable {right : Bool} [NeZero n]

theorem twinplateau18_window (ha : 1 < α) (hh : h ∈ Ioo 0 (log n)) :
    ∃ a b, a < h ∧ h < b ∧
      (∀ t ∈ Ioo a h, Orbit11Supports false n α t = {twinjump18J false n α h}) ∧
      (∀ t ∈ Ioo h b, Orbit11Supports false n α t = {twinjump18J true n α h}) := by
  obtain ⟨d,hd,hl⟩ := twinread18_local ha hh false
  obtain ⟨e,he,hr⟩ := twinread18_local ha hh true
  refine ⟨h-d,h+e,sub_lt_self _ hd.1,lt_add_of_pos_right _ he.1,?_,?_⟩
  · rintro t ⟨hu,hv⟩
    have hx := (hl (h-t) ⟨by linarith,by linarith⟩).trans (twinjump18_index ha hh false).2.2
    simpa [twinsides18At] using hx
  rintro t ⟨hu,hv⟩
  have hx := (hr (t-h) ⟨by linarith,by linarith⟩).trans (twinjump18_index ha hh true).2.2
  simpa [twinsides18At] using hx

theorem twinplateau18_inner (ha : 1 < α) (hx : x ∈ Ioo 0 (log n))
    (he : ∀ t ∈ Ioo a b, Orbit11Supports false n α t = {i}) (ht : x ∈ Ioo a b)
    (right : Bool) : twinjump18J right n α x = i := by
  apply twinjump18_pick ha hx right
  refine ⟨min (x-a) (b-x),lt_min (sub_pos.mpr ht.1) (sub_pos.mpr ht.2),?_⟩
  rintro t ⟨hl,hu⟩
  obtain ⟨h₁,h₂⟩ := lt_min_iff.mp hu
  have hr : twinsides18At right x t ∈ Ioo a b := by
    unfold twinsides18At
    split <;> constructor <;> linarith
  rw [he _ hr]
  exact mem_singleton _

end Selection
