import Run18SameTieKeys

/-! If both codes occur, their common size lies in an open entropy cell and the two costs coincide. -/
noncomputable section
open Real Set Filter
open scoped Topology
namespace Selection

variable {n k l m : ℕ} {α h u d : ℝ}

variable {i j : ℕ} {p q : Fin n → ℝ} [NeZero n]

theorem sametie18_contact (ha : 1 < α) (hh : 0 < h)
    (hl : 0 ∈ fill15Keys n α h) (hr : ⌈exp h⌉₊ ∈ fill15Keys n α h) :
    ∃ m : Fin (n+1), 1 < m.val ∧ h ∈ Ioo (log m.val) (log (((m.val+1:ℕ):ℝ))) ∧
      orbit11Track 1 0 m.val α h (1/2) = orbit11Track m.val 0 1 α h (1/2) := by
  have hL := fill15_key.mp hl
  have hR := fill15_key.mp hr
  have hb : ⌈exp h⌉₊ ≤ n := by
    have hs := sametie18_size ha hl
    rw [sametie18Size,if_pos rfl] at hs
    exact (twinties18_bounds ha hh hs).2.1
  obtain ⟨hk,hu⟩ : 3 ≤ ⌈exp h⌉₊ ∧ h < log ⌈exp h⌉₊ := by
    rcases fill15_range hL with H|H
    · exact ⟨H.2.1,H.2.2.1⟩
    exact (lt_irrefl _ H.1).elim
  have hk' : ⌈exp h⌉₊ ≠ 0 := by omega
  simp only [Fill15Hit,fill15Read,if_pos rfl,if_neg hk',if_neg hu.ne] at hL hR
  let r := ⌈exp h⌉₊-1
  refine ⟨⟨r,by dsimp [r]; omega⟩,?_⟩
  change 1 < r ∧ h ∈ Ioo (log r) (log (((r+1:ℕ):ℝ))) ∧
    orbit11Track 1 0 r α h (1/2) = orbit11Track r 0 1 α h (1/2)
  have hd : r+1 = ⌈exp h⌉₊ := by dsimp [r]; omega
  have hl' : log r < h := by
    rcases hL.2.1.2.2 with hw|hw
    · exact (one_ne_zero hw.1).elim
    exact hw.2.1
  refine ⟨by omega,⟨hl',by rwa [hd]⟩,?_⟩
  exact hR.2.2.2.trans ((congrArg (list12Endpoints α h)
    (show 1+0+r = r+0+1 by omega)).trans hL.2.2.2.symm)

end Selection
