import Bound17Node
import Bound17Box
import D17Reduction

noncomputable section
namespace Selection

/-- The remaining arithmetic and sampling obligations are separated.
The list of output codes is the original diagonal table. -/
def Bound17Rows (v : ℕ → List Bound17Triple) : Prop :=
  ∀ i, i < 115 → ∃ u, bound17Strip i (v i) u (diag17Row i) = true

def Bound17Values (v : ℕ → List Bound17Triple) : Prop :=
  ∀ i j, Node12Site i j →
    Bound17Samples ((v i).getD j (0,0,0)) (chart12Coord i) (chart12Coord j)

variable {v : ℕ → List Bound17Triple}

theorem bound17_entry (hr : Bound17Rows v) {i j : ℕ} (hh : Node12Site i j) :
    ∃ u, bound17Entry i j ((v i).getD j (0,0,0)) u (diag17At i j) = true := by
  obtain ⟨u,hq⟩ := hr i hh.1
  obtain ⟨_,hj,hij⟩ := hh
  have h := List.all_eq_true.mp hq (j/6) (List.mem_range.mpr (by omega))
  unfold bound17Chunk at h
  have h' := List.all_eq_true.mp h (j%6) (List.mem_range.mpr (by omega))
  have hl : j < min 215 (238-i) := by omega
  simp only [Nat.div_add_mod,if_pos hl] at h'
  exact ⟨_,h'⟩

theorem bound17_rounding (hr : Bound17Rows v) (hv : Bound17Values v) : D17Rounding := by
  intro d i j hh
  obtain ⟨u,h⟩ := bound17_entry hr hh
  obtain ⟨he,hf,hg⟩ := hv i j hh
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
  exact bound17_checked (hc i) (hc j) hx' hy' (chart12_no_tie i j)
    (bound17_box he) (bound17_box hf) (bound17_box hg) h d

theorem bound17_interval (hr : Bound17Rows v) (hv : Bound17Values v) {x y t : ℝ}
    (hx : x ∈ Set.Ioc (0:ℝ) (23/12)) (hy : y ∈ Set.Ioc (0:ℝ) 4)
    (hs : x+y < 4) (ht : t ∈ Set.Icc (1/8:ℝ) (1/4)) :
    0 < d16Kernel x y t :=
  d17_interval (bound17_rounding hr hv) hx hy hs ht

end Selection
