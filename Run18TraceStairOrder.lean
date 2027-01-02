import Run18TraceRankIndex

/-! The upper count at a smaller entropy never exceeds the lower count at a larger entropy. A difference between the counts identifies a cut. -/
noncomputable section
open Real Set Filter
open scoped Topology
namespace Selection

variable {ι : Type*} {F : Filter ι} {b : ι → ℝ} {u h x t y m s : ℝ}

variable {n : ℕ} {p : Fin (n+1) → ℝ} {j : Fin (n+1)}

variable {r g f : ι → ℝ} {N : ι → ℕ}

variable {a ε : ℝ} {l : ℕ}

theorem trstair18_order {N : ℕ} (H : Fin N → ℝ) (hxy : x < y) :
    (trrank18Rows H x).2 ≤ (trrank18Rows H y).1 := by
  unfold trrank18Rows
  dsimp only
  apply Nat.add_le_add_left
  apply Finset.card_le_card
  intro j hj
  obtain ⟨hm,he⟩ := Finset.mem_filter.mp hj
  exact Finset.mem_filter.mpr ⟨hm,lt_of_le_of_lt he hxy⟩

theorem trstair18_iff {N : ℕ} {H : Fin N → ℝ} (hm : StrictMono H) (h : ℝ) :
    (trrank18Rows H h).1 ≠ (trrank18Rows H h).2 ↔ ∃ i, h = H i := by
  constructor
  · intro he
    by_contra hn
    have hs : Finset.univ.filter (fun i => H i < h) = Finset.univ.filter (fun i => H i ≤ h) := by
      ext i
      have hi : H i ≠ h := fun ht => hn ⟨i,ht.symm⟩
      rw [Finset.mem_filter,Finset.mem_filter]
      exact and_congr_right' ⟨le_of_lt,fun hle => hle.lt_of_ne hi⟩
    apply he
    rw [trrank18Rows,hs]
  rintro ⟨i,rfl⟩
  rw [trrank18_tie hm]
  exact (Nat.lt_succ_self _).ne

end Selection
