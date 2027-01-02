import Run18TwinSidesResult

/-! The support indicator near zero lag agrees with membership in the adjacent support set. -/
noncomputable section
open Real Set Filter
open scoped Topology
namespace Selection

variable {n k l m : ℕ} {α h u d : ℝ}

open MeasureTheory
variable {x y a b : ℝ} {i j r : ℕ} {s : Set ℝ}
variable {right : Bool} [NeZero n]

omit [NeZero n] in
theorem twinread18_at (hh : h ∈ Ioo 0 (log n)) (right : Bool) (ht : x ∈ Ioo 0 (twinsides18R n h)) :
    twinsides18At right h x ∈ Ioo 0 (log n) := by
  have hx := ht.1
  obtain ⟨hl,hu⟩ := lt_min_iff.mp ht.2
  obtain ⟨hh₁,hh₂⟩ := hh
  unfold twinsides18At
  split <;> constructor <;> linarith

omit [NeZero n] in
theorem twinread18_cont (right : Bool) (h : ℝ) : Continuous (twinsides18At right h) := by
  cases right
  · exact continuous_const.sub continuous_id
  exact continuous_const.add continuous_id

theorem twinread18_local (ha : 1 < α) (hh : h ∈ Ioo 0 (log n)) (right : Bool) :
    ∃ d ∈ Ioc (0:ℝ) (twinsides18R n h), ∀ t ∈ Ioo (0:ℝ) d,
      Orbit11Supports false n α (twinsides18At right h t) = twinsides18Set right n α h := by
  obtain ⟨i,_,_,d,hd,he⟩ := twinsides18_unique ha hh right
  have hs : i ∈ twinsides18Set right n α h :=
    ⟨d,hd.1,fun t ht => by rw [he t ht]; exact mem_singleton _⟩
  obtain ⟨j,_,_,hj⟩ := twinsides18_result ha hh right
  rw [hj,mem_singleton_iff] at hs
  exact ⟨d,hd,fun t ht => (he t ht).trans (by rw [hs,hj])⟩

end Selection
