import Run18OrderCountRanks
import Run18OrderOuterResult

/-! Identify each entropy by the actual coexistence of two consecutive support sizes. The statement does not use an auxiliary equation for a crossing. -/
noncomputable section
open Real Set Filter
open scoped Topology
namespace Selection

variable {ι : Type*} {F : Filter ι} {b : ι → ℝ} {u h x t y m s : ℝ}

variable {n : ℕ} {p : Fin (n+1) → ℝ} {j : Fin (n+1)}

variable {r g f : ι → ℝ} {N : ι → ℕ}

variable {a ε : ℝ} {l : ℕ}

theorem ordcount18_inside [NeZero n] {H : Fin (n-1) → ℝ}
    (ht : ordouter18Law n ε u H) (i : Fin (n-1)) :
    H i ∈ Ioo 0 (log ↑(n+1 : ℕ)) := by
  have hh := (ht.2.1 i).1
  have hn : (2:ℝ) ≤ ↑(n+1 : ℕ) := by exact_mod_cast (Nat.succ_le_succ (NeZero.pos n))
  exact ⟨hh.1,hh.2.trans_le (Real.log_le_log (by norm_num) hn)⟩

theorem ordcount18_unique [NeZero n] {H : Fin (n-1) → ℝ}
    (ht : ordouter18Law n ε u H) (i : Fin (n-1)) :
    ∃! h, h ∈ Ioo 0 (log ↑(n+1 : ℕ)) ∧
      i.val+2 ∈ trsupp18Sizes n u h ∧ i.val+3 ∈ trsupp18Sizes n u h := by
  have hi := ordcount18_inside ht i
  refine ⟨H i,⟨hi,?_⟩,fun h hh =>
    ordcount18_identify ht.1 i (ht.2.2 h hh.1) hh.2.1 hh.2.2⟩
  rw [ordcount18_rank ht.1 i (ht.2.2 _ hi)]
  exact ⟨Or.inl rfl,Or.inr rfl⟩

end Selection
