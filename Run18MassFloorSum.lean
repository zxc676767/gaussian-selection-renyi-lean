import Run18MassFloorRead
import Run18MassFloorBound

/-! Weighted sums begin at k plus one above the entropy anchor log k. -/
noncomputable section
open Real Set Filter
open scoped Topology
namespace Selection

variable {n k l m : ℕ} {α h u d : ℝ}

open MeasureTheory
variable {r j i : ℕ} {c v : ℝ} {right : Bool}
variable [NeZero n] [NeZero k]

def massfloor18Index (right : Bool) (n k : ℕ) (α h : ℝ) : ℤ :=
  ∑ j ∈ Finset.Icc (k+1) n, if 0 < massfloor18L right n k j α h then (j:ℤ) else 0

def massfloor18D (n k : ℕ) (α h : ℝ) :=
  massfloor18Index false n k α h - massfloor18Index true n k α h

theorem massfloor18_index (ha : 1 < α) (hk : k ≤ n)
    (hh : h ∈ Ioo (log k) (log n)) (t : Bool) :
    massfloor18Index t n k α h = twinjump18J t n α h := by
  have h₀ := log_nonneg (show (1:ℝ) ≤ k by exact_mod_cast Nat.one_le_iff_ne_zero.mpr (NeZero.ne k))
  have he : h ∈ Ioo 0 (log n) := ⟨h₀.trans_lt hh.1,hh.2⟩
  have hl : k+1 ≤ twinjump18J t n α h := massfloor18_bound ha hh t
  obtain ⟨_,hu,hj⟩ := twinjump18_index ha he t
  simp only [massfloor18Index,massfloor18_read ha hk he,hj,mem_singleton_iff]
  simp [hl,hu]

theorem massfloor18_sum (ha : 1 < α) (hk : k ≤ n) (hh : h ∈ Ioo (log k) (log n)) :
    massfloor18D n k α h =
      (twinjump18J false n α h:ℤ) - (twinjump18J true n α h:ℤ) := by
  rw [massfloor18D,massfloor18_index ha hk hh,massfloor18_index ha hk hh]

end Selection
