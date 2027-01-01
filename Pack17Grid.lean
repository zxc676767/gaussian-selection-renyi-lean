import Pack17Apply

namespace Selection

def Pack17Products (L R : ℤ → ℕ) (v : ℕ → List Bound17Triple) : Prop :=
  ∀ i j, Node12Site i j →
    let p := (v i).getD j (0,0,0)
    Pack17Check p.1 (L (dot17Shift i)) (R (dot17Pair (i+j))) ∧
    Pack17Check p.2.1 (L (-dot17Shift i)) (R (dot17Shift j)) ∧
    Pack17Check p.2.2 (L (-dot17Pair (i+j))) (R (-dot17Shift j))

variable {w : Dot17Vector} {F : ℤ → Dot17Vector} {v : ℕ → List Bound17Triple}

/-- A single unsigned integer product per finite sum. Both packed
operands must be tied to the same univariate tables used in the proof. -/
theorem pack17_rounding (hr : Bound17Rows v) (hw : Dot17Weights w)
    (hf : Dot17Columns F)
    (hp : Pack17Products (fun j => pack17Left w (F j)) (fun j => pack17Right (F j)) v) :
    D17Rounding := by
  apply bound17_rounding hr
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
  exact ⟨pack17_sample hw hx.1 hz.1 ha,pack17_sample hw hx.2 hy.1 hb,
    pack17_sample hw hz.2 hy.2 hc⟩

end Selection
