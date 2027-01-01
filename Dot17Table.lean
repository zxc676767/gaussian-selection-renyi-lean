import Bound17Grid
import Dot17Sum

noncomputable section
namespace Selection

def dot17Shift (i : ℕ) : ℤ := 4*i-43
def dot17Pair (k : ℕ) : ℤ := 4*k-86

/-- Every required CDF shift is either a grid abscissa or the sum
of two abscissae, possibly with a sign change. -/
def Dot17Columns (F : ℤ → Dot17Vector) : Prop :=
  (∀ i < 215, Dot17Phi (F (dot17Shift i)) (chart12Coord i) ∧
    Dot17Phi (F (-dot17Shift i)) (-chart12Coord i)) ∧
  (∀ k < 238, Dot17Phi (F (dot17Pair k)) ((dot17Pair k:ℝ)/192) ∧
    Dot17Phi (F (-dot17Pair k)) (-((dot17Pair k:ℝ)/192)))

def Dot17Products (w : Dot17Vector) (F : ℤ → Dot17Vector)
    (v : ℕ → List Bound17Triple) : Prop :=
  ∀ i j, Node12Site i j →
    let p := (v i).getD j (0,0,0)
    Dot17Check p.1 w (F (dot17Shift i)) (F (dot17Pair (i+j))) ∧
    Dot17Check p.2.1 w (F (-dot17Shift i)) (F (dot17Shift j)) ∧
    Dot17Check p.2.2 w (F (-dot17Pair (i+j))) (F (-dot17Shift j))

variable {w : Dot17Vector} {F : ℤ → Dot17Vector} {v : ℕ → List Bound17Triple}

theorem dot17_values (hw : Dot17Weights w) (hf : Dot17Columns F)
    (hp : Dot17Products w F v) : Bound17Values v := by
  intro i j hij
  obtain ⟨hi,hj,hk⟩ := hij
  obtain ⟨ha,hb,hc⟩ := hp i j ⟨hi,hj,hk⟩
  have hx := hf.1 i (by omega)
  have hy := hf.1 j hj
  have hz := hf.2 (i+j) (by omega)
  have he : (dot17Pair (i+j):ℝ)/192 = chart12Coord i + chart12Coord j := by
    unfold dot17Pair chart12Coord
    push_cast
    ring
  rw [he] at hz
  exact ⟨dot17_sample hw hx.1 hz.1 ha,dot17_sample hw hx.2 hy.1 hb,
    dot17_sample hw hz.2 hy.2 hc⟩

theorem dot17_rounding (hr : Bound17Rows v) (hw : Dot17Weights w)
    (hf : Dot17Columns F) (hp : Dot17Products w F v) : D17Rounding :=
  bound17_rounding hr (dot17_values hw hf hp)

end Selection
