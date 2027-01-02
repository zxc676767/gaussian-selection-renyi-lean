import Run18TwinSpanLeft

/-! The two durations recover both endpoints and the full length, away from a finite exceptional set. -/
noncomputable section
open Real Set Filter
open scoped Topology
namespace Selection

variable {n k l m : ℕ} {α h u d : ℝ}

open MeasureTheory
variable {x y a b : ℝ} {i j r : ℕ} {s : Set ℝ}
variable {right : Bool} [NeZero n]

theorem twinspan18_right (ha : 1 < α) (H : TwinGap18 n α a b)
    (hh : h ∈ Ioo a b) (he : h ∉ twincells18E n α) :
    twinlag18T true n (twincells18J n α h) α h = b-h := by
  have hl := hh.1
  have hu := hh.2
  have hu' := H.upper
  rw [twinlag18T]
  apply twinspan18_length
  · change b-h ∈ Icc 0 (log n-h)
    exact ⟨sub_nonneg.mpr hu.le,sub_le_sub_right hu' h⟩
  · rintro x ⟨_,hx⟩
    apply twinspan18_vanish ha
    rintro t ⟨ht,ht'⟩ ht''
    have hs : twinsides18At true h t ∈ Ioo a b := by
      change h+t ∈ Ioo a b
      constructor <;> linarith
    rw [twinedges18_result ha H hh he hs ht'']
    exact mem_singleton _
  rintro x ⟨hx,hx'⟩
  change x < log n - h at hx'
  obtain ⟨z,hz,hm⟩ := twinedges18_after ha H hh he (by linarith)
  apply twinspan18_fail ha true (a:=b-h) (b:=min x (z-h))
    (lt_min hx (by linarith)) (by linarith) (min_le_left _ _)
  rintro t ⟨ht,ht'⟩
  have ht'' := (lt_min_iff.mp ht').2
  apply hm
  change h+t ∈ Ioo b z
  constructor <;> linarith

def twinspan18U (n : ℕ) (α h : ℝ) := h - twinlag18T false n (twincells18J n α h) α h

def twinspan18S (n : ℕ) (α h : ℝ) := twinlag18T false n (twincells18J n α h) α h +
  twinlag18T true n (twincells18J n α h) α h

theorem twinspan18_result (ha : 1 < α) (H : TwinGap18 n α a b)
    (hh : h ∈ Ioo a b) (he : h ∉ twincells18E n α) :
    twinspan18U n α h = a ∧ twinspan18S n α h = b-a := by
  rw [twinspan18U,twinspan18S,twinspan18_left ha H hh he,twinspan18_right ha H hh he]
  constructor <;> ring

end Selection
