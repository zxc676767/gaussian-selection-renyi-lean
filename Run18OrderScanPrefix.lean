import Run18OrderScanCode

/-! The right-hand minimum is attained on the exact prefix and is a lower bound for every right cost already read. -/
noncomputable section
open Real Set Filter
open scoped Topology
namespace Selection

variable {n k l m : ℕ} {α h u d : ℝ}

variable {D r s i j : ℕ} {L R : ℕ → ℝ}

theorem orderscan18_prefix (L R : ℕ → ℝ) (D k : ℕ) :
    ∃ j ∈ Icc 2 (k+2), (orderscan18Run L R D k).running = R j ∧
      ∀ i ∈ Icc 2 (k+2), (orderscan18Run L R D k).running ≤ R i := by
  induction k with
  | zero =>
    refine ⟨2,⟨le_rfl,le_rfl⟩,rfl,?_⟩
    intro i hi
    have he : i = 2 := le_antisymm hi.2 hi.1
    rw [he]
    exact le_rfl
  | succ k ih =>
    obtain ⟨j,⟨hj,hj'⟩,he,hb⟩ := ih
    have hl (i : ℕ) (hi : i ∈ Icc 2 (k+1+2)) :
        (orderscan18Run L R D (k+1)).running ≤ R i := by
      rw [(orderscan18_step L R D k).1]
      obtain ⟨hi,hi'⟩ := hi
      by_cases hu : i ≤ k+2
      · exact (min_le_left _ _).trans (hb i ⟨hi,hu⟩)
      rw [show i = k+3 by omega]
      exact min_le_right _ _
    rcases min_choice (orderscan18Run L R D k).running (R (k+3)) with hm|hm
    · exact ⟨j,⟨hj,by omega⟩,((orderscan18_step L R D k).1.trans hm).trans he,hl⟩
    exact ⟨k+3,⟨by omega,le_rfl⟩,(orderscan18_step L R D k).1.trans hm,hl⟩

end Selection
