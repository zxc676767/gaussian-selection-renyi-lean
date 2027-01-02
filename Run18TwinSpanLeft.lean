import Run18TwinSpanBase
import Run18TwinEdgesResult
import Run18TwinLagResult

/-! The backward duration is exactly the distance to the preceding actual change or to entropy zero. -/
noncomputable section
open Real Set Filter
open scoped Topology
namespace Selection

variable {n k l m : ℕ} {α h u d : ℝ}

open MeasureTheory
variable {x y a b : ℝ} {i j r : ℕ} {s : Set ℝ}
variable {right : Bool} [NeZero n]

theorem twinspan18_left (ha : 1 < α) (H : TwinGap18 n α a b)
    (hh : h ∈ Ioo a b) (he : h ∉ twincells18E n α) :
    twinlag18T false n (twincells18J n α h) α h = h-a := by
  have hl := hh.1
  have hu := hh.2
  have hl' := H.lower
  rw [twinlag18T]
  apply twinspan18_length
  · change h-a ∈ Icc 0 h
    exact ⟨sub_nonneg.mpr hl.le,sub_le_self _ hl'⟩
  · rintro x ⟨_,hx⟩
    apply twinspan18_vanish ha
    rintro t ⟨ht,ht'⟩ ht''
    have hs : twinsides18At false h t ∈ Ioo a b := by
      change h-t ∈ Ioo a b
      constructor <;> linarith
    rw [twinedges18_result ha H hh he hs ht'']
    exact mem_singleton _
  rintro x ⟨hx,hx'⟩
  change x < h at hx'
  obtain ⟨z,hz,hm⟩ := twinedges18_before ha H hh he (by linarith)
  apply twinspan18_fail ha false (a:=h-a) (b:=min x (h-z))
    (lt_min hx (by linarith)) (by linarith) (min_le_left _ _)
  rintro t ⟨ht,ht'⟩
  have ht'' := (lt_min_iff.mp ht').2
  apply hm
  change h-t ∈ Ioo z a
  constructor <;> linarith

end Selection
