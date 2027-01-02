import Run18PhaseWidthInterior

/-! A continuous function that can be strictly increased to the right at every point has its unique maximum at the right endpoint. The reflected statement treats leftward improvement. -/
noncomputable section
open Real Set Filter
open scoped Topology
namespace Selection

variable {n k l m : ℕ} {α h u d : ℝ}

variable {x y a b c v e K L M A B C β : ℝ}
variable {F G : ℝ → ℝ} {upper : Bool}
open MeasureTheory

theorem phaseorder18_max_right (hu : u < v) (hc : ContinuousOn F (Icc u v))
    (hr : ∀ t ∈ Ico u v, ∃ x ∈ Icc u v, F t < F x) :
    F u < F v := by
  have hl := left_mem_Icc.mpr hu.le
  obtain ⟨x,hx,he⟩ := isCompact_Icc.exists_isMaxOn ⟨u,hl⟩ hc
  have heq : x = v := hx.2.eq_or_lt.resolve_right (by
    intro h
    obtain ⟨y,hy,hxy⟩ := hr x ⟨hx.1,h⟩
    exact (not_lt_of_ge (he hy)) hxy)
  obtain ⟨y,hy,huy⟩ := hr u ⟨le_rfl,hu⟩
  rw [← heq]
  exact huy.trans_le (he hy)

theorem phaseorder18_max_left (hu : u < v) (hc : ContinuousOn F (Icc u v))
    (hr : ∀ t ∈ Ioc u v, ∃ x ∈ Icc u v, F t < F x) :
    F v < F u := by
  have hl := left_mem_Icc.mpr hu.le
  obtain ⟨x,hx,he⟩ := isCompact_Icc.exists_isMaxOn ⟨u,hl⟩ hc
  have heq : u = x := hx.1.eq_or_lt.resolve_right (by
    intro h
    obtain ⟨y,hy,hxy⟩ := hr x ⟨h,hx.2⟩
    exact (not_lt_of_ge (he hy)) hxy)
  obtain ⟨y,hy,hvy⟩ := hr v ⟨hu,le_rfl⟩
  rw [heq]
  exact hvy.trans_le (he hy)

end Selection
