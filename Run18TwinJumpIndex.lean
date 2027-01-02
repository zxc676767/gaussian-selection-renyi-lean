import Run18TwinSidesResult

/-! Canonical numerical indices for the left and right minimizing supports. -/
noncomputable section
open Real Set Filter
open scoped Topology
namespace Selection

variable {n k l m : ℕ} {α h u d : ℝ}

open MeasureTheory
variable {x y a b : ℝ} {i j r : ℕ} {s : Set ℝ}
variable {right : Bool} [NeZero n]

def twinjump18J (right : Bool) (n : ℕ) (α h : ℝ) := sInf (twinsides18Set right n α h)

def twinjump18E (n : ℕ) (α : ℝ) :=
  {h ∈ Ioo 0 (log n) | twinjump18J false n α h ≠ twinjump18J true n α h}

theorem twinjump18_index (ha : 1 < α) (hh : h ∈ Ioo 0 (log n)) (right : Bool) :
    2 ≤ twinjump18J right n α h ∧ twinjump18J right n α h ≤ n ∧
      twinsides18Set right n α h = {twinjump18J right n α h} := by
  obtain ⟨i,hl,hu,he⟩ := twinsides18_result ha hh right
  rw [twinjump18J,he,csInf_singleton]
  exact ⟨hl,hu,rfl⟩

theorem twinjump18_pick (ha : 1 < α) (hh : h ∈ Ioo 0 (log n)) (right : Bool)
    (hi : i ∈ twinsides18Set right n α h) : twinjump18J right n α h = i := by
  rw [(twinjump18_index ha hh right).2.2,mem_singleton_iff] at hi
  exact hi.symm

theorem twinjump18_off (ha : 1 < α) (hh : h ∈ Ioo 0 (log n))
    (he : h ∉ twincells18E n α) (right : Bool) : twinjump18J right n α h = twincells18J n α h := by
  obtain ⟨d,hd,hu⟩ := Metric.eventually_nhds_iff.mp (twincells18_local ha hh he)
  apply twinjump18_pick ha hh right
  refine ⟨d,hd,fun t ht => ?_⟩
  have hx : dist (twinsides18At right h t) h < d := by
    obtain ⟨ht₁,ht₂⟩ := ht
    rw [Real.dist_eq,abs_lt,twinsides18At]
    split <;> constructor <;> linarith
  rw [hu hx]
  exact mem_singleton _

theorem twinjump18_finite (ha : 1 < α) : (twinjump18E n α).Finite := by
  apply (twincells18_finite (n:=n) ha).subset
  rintro h ⟨hh,hn⟩
  by_contra he
  exact hn ((twinjump18_off ha hh he false).trans (twinjump18_off ha hh he true).symm)

end Selection
