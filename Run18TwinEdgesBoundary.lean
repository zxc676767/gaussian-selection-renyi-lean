import Run18TwinGapNext
import Run18TwinPlateauResult

/-! At a genuine endpoint the adjacent index inside the interval agrees with its unique regular value. -/
noncomputable section
open Real Set Filter
open scoped Topology
namespace Selection

variable {n k l m : ℕ} {α h u d : ℝ}

open MeasureTheory
variable {x y a b : ℝ} {i j r : ℕ} {s : Set ℝ}
variable {right : Bool} [NeZero n]

theorem twinedges18_start (ha : 1 < α) (H : TwinGap18 n α a b) (hh : h ∈ Ioo a b)
    (hl : 0 < a) : twinjump18J true n α h = twinjump18J true n α a := by
  have hj := H.left.resolve_left hl.ne'
  obtain ⟨_,v,_,hv,_,he⟩ := twinplateau18_window ha hj.1
  obtain ⟨t,ht,hu⟩ := exists_between (lt_min H.sep hv)
  obtain ⟨htb,htv⟩ := lt_min_iff.mp hu
  have hm : t ∈ Ioo a b := ⟨ht,htb⟩
  exact (twinplateau18_result ha isPreconnected_Ioo H.inside hh hm).trans
    (twinplateau18_inner ha (H.inside hm).1 he ⟨ht,htv⟩ true)

theorem twinedges18_end (ha : 1 < α) (H : TwinGap18 n α a b) (hh : h ∈ Ioo a b)
    (hu : b < log n) : twinjump18J true n α h = twinjump18J false n α b := by
  have hj := H.right.resolve_left hu.ne
  obtain ⟨u,_,hu',_,he,_⟩ := twinplateau18_window ha hj.1
  obtain ⟨t,ht,hv⟩ := exists_between (max_lt H.sep hu')
  obtain ⟨hat,hut⟩ := max_lt_iff.mp ht
  have hm : t ∈ Ioo a b := ⟨hat,hv⟩
  exact (twinplateau18_result ha isPreconnected_Ioo H.inside hh hm).trans
    (twinplateau18_inner ha (H.inside hm).1 he ⟨hut,hv⟩ true)

end Selection
