import Orbit11Count

/-! A finite zero set is fully extracted by a depth no larger than its cardinality. -/
noncomputable section
open Real Set Filter
open scoped Topology
namespace Selection

variable {n k l m : ℕ} {α h u d : ℝ}

variable {F : ℝ → ℝ} {a b x : ℝ} {j : ℕ}

def rootdepth18Set (F : ℝ → ℝ) (a b : ℝ) := {x | x ∈ Ioo a b ∧ F x = 0}

theorem rootdepth18_bound (hc : ContinuousOn F (Ioo 0 1)) (ha : 0 ≤ a) (hb : b ≤ 1)
    (hf : (rootdepth18Set F a b).Finite) (x : ℝ) :
    x ∈ orbit11Hits F (rootdepth18Set F a b).ncard a b ↔ x ∈ Ioo a b ∧ F x = 0 := by
  apply orbit11_hits_complete hc ha hb
  intro S hs
  rw [Set.ncard_eq_toFinset_card _ hf]
  exact Finset.card_le_card fun y hy => hf.mem_toFinset.mpr (hs y hy)

end Selection
