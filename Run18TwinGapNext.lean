import Run18TwinJumpIndex
import Mathlib.Order.ConditionallyCompleteLattice.Finset

/-! The gap after a change ends at the next change or the upper endpoint. -/
noncomputable section
open Real Set Filter
open scoped Topology
namespace Selection

variable {n k l m : ℕ} {α h u d : ℝ}

open MeasureTheory
variable {x y a b : ℝ} {i j r : ℕ} {s : Set ℝ}
variable {right : Bool} [NeZero n]

def twingap18V (n : ℕ) (α u : ℝ) :=
  sInf (insert (Real.log n) (twinjump18E n α) ∩ Ioi u)

def twingap18U (n : ℕ) (α h : ℝ) :=
  sSup (insert (0:ℝ) (twinjump18E n α) ∩ Iio h)

structure TwinGap18 (n : ℕ) (α a b : ℝ) : Prop where
  lower : 0 ≤ a
  sep : a < b
  upper : b ≤ log n
  left : a = 0 ∨ a ∈ twinjump18E n α
  right : b = log n ∨ b ∈ twinjump18E n α
  inside : Ioo a b ⊆ Ioo 0 (log n) \ twinjump18E n α

theorem twingap18_le (ha : 1 < α) (hb : b ∈ twinjump18E n α) (hab : a < b) :
    twingap18V n α a ≤ b := by
  have hf : (insert (Real.log n) (twinjump18E n α) ∩ Ioi a).Finite :=
    ((twinjump18_finite (n:=n) ha).insert _).subset inter_subset_left
  exact csInf_le hf.bddBelow ⟨Or.inr hb,hab⟩

theorem twingap18_next (ha : 1 < α) (hl : a = 0 ∨ a ∈ twinjump18E n α)
    (hu : a < log n) : TwinGap18 n α a (twingap18V n α a) := by
  let S := insert (log (n:ℝ)) (twinjump18E n α) ∩ Ioi a
  have hf : S.Finite := ((twinjump18_finite (n:=n) ha).insert _).subset inter_subset_left
  have ht : log n ∈ S := ⟨Or.inl rfl,hu⟩
  have hv : twingap18V n α a ∈ S := Set.Nonempty.csInf_mem ⟨_,ht⟩ hf
  have h₀ : 0 ≤ a := hl.elim (fun e => e.ge) (fun h => h.1.1.le)
  have h₁ : twingap18V n α a ≤ log n := csInf_le hf.bddBelow ht
  refine ⟨h₀,hv.2,h₁,hl,hv.1,?_⟩
  intro t ht'
  exact ⟨⟨h₀.trans_lt ht'.1,ht'.2.trans_le h₁⟩,
    fun e => (not_le.mpr ht'.2) (twingap18_le ha e ht'.1)⟩

end Selection
