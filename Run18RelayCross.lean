import Jump18First
import Orbit12Update

/-! Exact descriptions of the two kinds of reversals by ordered
pairs of widths. The order parameter is not shifted in this file. -/
noncomputable section
open Real Set Filter
open scoped Topology
namespace Selection


def Relay18Cross (strict : Bool) (n k : ℕ) [NeZero n] (α : ℝ) :=
  ∃ u v, 0 ≤ u ∧ u < v ∧ v ≤ orbit11UniformWidth k ∧
    Orbit12Rel strict α (orbit12Cut n k u) ∧ Orbit12Rel strict (orbit12Cut n k v) α

variable {n : ℕ} [NeZero n] {α : ℝ}

theorem relay18_cross (strict : Bool) (ha : 1 < α) :
    Jump18Reversal strict n α ↔ ∃ k, 2 ≤ k ∧ k < n ∧ Relay18Cross strict n k α := by
  rw [jump18_test strict ha]
  constructor
  · rintro ⟨j,_,hj,h⟩
    exact ⟨j+2,by omega,hj,(orbit12_diagram_band strict α hj.le).mp h⟩
  rintro ⟨k,hk,hn,h⟩
  obtain ⟨j,rfl⟩ : ∃ j, k = j+2 := ⟨k-2,by omega⟩
  exact ⟨j,Finset.mem_range.mpr (by omega),hn,(orbit12_diagram_band strict α hn.le).mpr h⟩

omit [NeZero n] in
theorem relay18_from_last (strict : Bool) (ha : 1 < α) (hn : 2 ≤ n)
    (h : Relay18Cross strict (n+1) n α) :
    Jump18Reversal strict (n+1) α :=
  (relay18_cross strict ha).mpr ⟨n,hn,Nat.lt_succ_self n,h⟩

end Selection
