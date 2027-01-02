import Run18TwinJumpResult

/-! Above an entropy anchor both one-sided minimizing sizes exceed its rank, even at a discontinuity. -/
noncomputable section
open Real Set Filter
open scoped Topology
namespace Selection

variable {n k l m : ℕ} {α h u d : ℝ}

open MeasureTheory
variable {r j i : ℕ} {c v : ℝ} {right : Bool}
variable [NeZero n] [NeZero k]

theorem massfloor18_bound (ha : 1 < α) (hh : h ∈ Ioo (log k) (log n)) (right : Bool) :
    k < twinjump18J right n α h := by
  have h₀ := log_nonneg (show (1:ℝ) ≤ k by exact_mod_cast Nat.one_le_iff_ne_zero.mpr (NeZero.ne k))
  have he : h ∈ Ioo 0 (log n) := ⟨h₀.trans_lt hh.1,hh.2⟩
  have hm := (twinjump18_index ha he right).2.2
  have hs : twinjump18J right n α h ∈ twinsides18Set right n α h := by
    rw [hm]
    exact mem_singleton _
  obtain ⟨d,hd,ht⟩ := hs
  obtain ⟨t,hp,hq⟩ := exists_between (lt_min hd (sub_pos.mpr hh.1))
  obtain ⟨htd,htk⟩ := lt_min_iff.mp hq
  have hu : log k < twinsides18At right h t := by
    unfold twinsides18At
    split <;> linarith only [htk,hp]
  have hv := (twinties18_bounds ha (h₀.trans_lt hu) (ht t ⟨hp,htd⟩)).2.2
  by_contra! hl
  have hj : (0:ℝ) < twinjump18J right n α h := Nat.cast_pos.mpr
    (lt_of_lt_of_le (by decide) (twinjump18_index ha he right).1)
  exact hu.not_le (hv.trans (Real.log_le_log hj (Nat.cast_le.mpr hl)))

end Selection
