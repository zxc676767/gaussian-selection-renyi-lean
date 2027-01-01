import Ball12Strip
import Ball12Node
import Node12Final

noncomputable section
namespace Selection

def Tile12Verified (i : ℕ) := ∃ q, ball12Strip i (node12Row i) q = true

theorem tile12_entry {i j : ℕ} (hh : Node12Site i j) (hv : Tile12Verified i) :
    ∃ u, ball12Entry i j u (node12At i j) = true := by
  obtain ⟨q,hq⟩ := hv
  obtain ⟨_,hj,hij⟩ := hh
  have h := List.all_eq_true.mp hq (j/6) (List.mem_range.mpr (by omega))
  unfold ball12Chunk at h
  have h' := List.all_eq_true.mp h (j%6) (List.mem_range.mpr (by omega))
  have hl : j < min 215 (238-i) := by omega
  simp only [Nat.div_add_mod,if_pos hl] at h'
  exact ⟨_,h'⟩

theorem tile12_bound {i j : ℕ} (hh : Node12Site i j) (hv : Tile12Verified i) (d : Bool) :
    |10^16*chart12Table (node12Fn d) i j - (node12Code d (node12At i j) : ℝ)| ≤ 1 := by
  obtain ⟨u,h⟩ := tile12_entry hh hv
  have hc (k : ℕ) : (↑(4*(k:ℤ)-43):ℝ)/192 = chart12Coord k := by
    unfold chart12Coord
    push_cast
    rfl
  have hx := chart12_coord_left (Nat.le_of_lt_succ hh.1)
  have hy := chart12_coord (Nat.le_of_lt_succ hh.2.1)
  have hx' : |chart12Coord i| ≤ 9/4 := abs_le.mpr
    ⟨by linarith only [hx.1],by linarith only [hx.2]⟩
  have hy' : |chart12Coord j| ≤ 9/2 := abs_le.mpr
    ⟨by linarith only [hy.1],by linarith only [hy.2]⟩
  exact ball12_checked (hc i) (hc j) hx' hy' (chart12_no_tie i j) h d

theorem tile12_rounding (hall : ∀ i, i < 115 → Tile12Verified i) : Node12Rounding :=
  fun d i _ hh => tile12_bound hh (hall i hh.1) d

end Selection
