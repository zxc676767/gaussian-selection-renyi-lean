import Run18TwinEdgesBoundary

/-! At a regular point the least winner persists throughout the interval except for finitely many exceptional levels. -/
noncomputable section
open Real Set Filter
open scoped Topology
namespace Selection

variable {n k l m : ℕ} {α h u d : ℝ}

open MeasureTheory
variable {x y a b : ℝ} {i j r : ℕ} {s : Set ℝ}
variable {right : Bool} [NeZero n]

theorem twinedges18_result (ha : 1 < α) (H : TwinGap18 n α a b)
    (hh : h ∈ Ioo a b) (he : h ∉ twincells18E n α)
    (hx : x ∈ Ioo a b) (hx' : x ∉ twincells18E n α) :
    Orbit11Supports false n α x = {twincells18J n α h} := by
  have hg := twinplateau18_result ha isPreconnected_Ioo H.inside hx hh
  rw [twinjump18_off ha (H.inside hx).1 hx' true,
    twinjump18_off ha (H.inside hh).1 he true] at hg
  rw [← hg]
  exact (twincells18_local ha (H.inside hx).1 hx').self_of_nhds

theorem twinedges18_before (ha : 1 < α) (H : TwinGap18 n α a b)
    (hh : h ∈ Ioo a b) (he : h ∉ twincells18E n α) (hl : 0 < a) :
    ∃ z < a, ∀ t ∈ Ioo z a, twincells18J n α h ∉ Orbit11Supports false n α t := by
  have hj := H.left.resolve_left hl.ne'
  obtain ⟨z,_,hz,_,he',_⟩ := twinplateau18_window ha hj.1
  refine ⟨z,hz,fun t ht => ?_⟩
  rw [he' t ht,mem_singleton_iff,← twinjump18_off ha (H.inside hh).1 he true,
    twinedges18_start ha H hh hl]
  exact Ne.symm hj.2

theorem twinedges18_after (ha : 1 < α) (H : TwinGap18 n α a b)
    (hh : h ∈ Ioo a b) (he : h ∉ twincells18E n α) (hu : b < log n) :
    ∃ z > b, ∀ t ∈ Ioo b z, twincells18J n α h ∉ Orbit11Supports false n α t := by
  have hj := H.right.resolve_left hu.ne
  obtain ⟨_,z,_,hz,_,he'⟩ := twinplateau18_window ha hj.1
  refine ⟨z,hz,fun t ht => ?_⟩
  rw [he' t ht,mem_singleton_iff,← twinjump18_off ha (H.inside hh).1 he true,
    twinedges18_end ha H hh hu]
  exact hj.2

end Selection
