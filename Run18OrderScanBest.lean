import Run18OrderScanPrefix

/-! The best register always contains the cost of an admissible pair, and no admissible pair in the processed rows has smaller cost. -/
noncomputable section
open Real Set Filter
open scoped Topology
namespace Selection

variable {n k l m : ℕ} {α h u d : ℝ}

variable {D r s i j : ℕ} {L R : ℕ → ℝ}

theorem orderscan18_best (L R : ℕ → ℝ) (hd : 0 < D) (k : ℕ) :
    (∃ i j, (i,j) ∈ orderdrop18E (k+2+D) D ∧ (orderscan18Run L R D k).best = L i + R j) ∧
    ∀ i j, (i,j) ∈ orderdrop18E (k+2+D) D → (orderscan18Run L R D k).best ≤ L i + R j := by
  induction k with
  | zero =>
    refine ⟨⟨2+D,2,⟨le_rfl,lt_add_of_pos_right 2 hd,le_rfl,by simp⟩,rfl⟩,?_⟩
    intro i j hp
    change 2 ≤ j ∧ j < i ∧ i ≤ 0+2+D ∧ D ≤ i-j at hp
    rw [show i = 2+D by omega,show j = 2 by omega]
    exact le_rfl
  | succ k ih =>
    have hs := (orderscan18_step L R D k).2
    obtain ⟨j,⟨hj,hj'⟩,he,hb⟩ := orderscan18_prefix L R D (k+1)
    constructor
    · rcases min_choice (orderscan18Run L R D k).best
        (L (k+3+D) + (orderscan18Run L R D (k+1)).running) with hm|hm
      · obtain ⟨i,r,⟨hr,hr',hi,hd'⟩,hv⟩ := ih.1
        exact ⟨i,r,⟨hr,hr',hi.trans (Nat.add_le_add_right (Nat.le_succ _) D),hd'⟩,
          (hs.trans hm).trans hv⟩
      refine ⟨k+3+D,j,?_,?_⟩
      · change 2 ≤ j ∧ j < k+3+D ∧ k+3+D ≤ k+1+2+D ∧ D ≤ k+3+D-j
        omega
      rw [hs,hm,he]
    intro i r hp
    change 2 ≤ r ∧ r < i ∧ i ≤ k+1+2+D ∧ D ≤ i-r at hp
    rw [hs]
    by_cases hu : i ≤ k+2+D
    · exact (min_le_left _ _).trans (ih.2 i r ⟨hp.1,hp.2.1,hu,hp.2.2.2⟩)
    rw [show i = k+3+D by omega]
    exact (min_le_right _ _).trans (add_le_add le_rfl (hb r ⟨hp.1,by omega⟩))

end Selection
