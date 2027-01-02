import Run18TraceStairUniform

/-! Evaluate the two prefix counts below all cuts or above all cuts, including an empty list of cuts. -/
noncomputable section
open Real Set Filter
open scoped Topology
namespace Selection

variable {ι : Type*} {F : Filter ι} {b : ι → ℝ} {u h x t y m s : ℝ}

variable {n : ℕ} {p : Fin (n+1) → ℝ} {j : Fin (n+1)}

variable {r g f : ι → ℝ} {N : ι → ℕ}

variable {a ε : ℝ} {l : ℕ}

theorem ordouter18_lower {H : Fin (n-1) → ℝ} (hl : ∀ i, h < H i) :
    trrank18Rows H h = (1,1) := by
  have hs (i : Fin (n-1)) := not_lt.mpr (hl i).le
  have hw (i : Fin (n-1)) := (hl i).not_le
  simp [trrank18Rows,hs,hw]

theorem ordouter18_upper [NeZero n] {H : Fin (n-1) → ℝ} (hu : ∀ i, H i < h) :
    trrank18Rows H h = (n,n) := by
  have hw (i : Fin (n-1)) := (hu i).le
  have ht : 1+(n-1) = n := by have := NeZero.pos n; omega
  simp [trrank18Rows,hu,hw,ht]

theorem ordouter18_profile {H : Fin (n-1) → ℝ} (hu : 0 < u)
    (hr : trrank18Rows H h = (l,l)) (hl : 0 < l) (hn : l ≤ n)
    (hc : tailflat18Class n (1+u) h l) : trstair18Profile n u h H := by
  have ha := lt_add_of_pos_right (1:ℝ) hu
  have hv : tailzone18Valid n (1+u) h (l,l) := ⟨hl,hn,Or.inl ⟨rfl,hc⟩⟩
  unfold trstair18Profile
  dsimp only
  rw [hr]
  exact ⟨hv,tailzone18_set ha hv,tailzone18_count ha hv⟩

end Selection
