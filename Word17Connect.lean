import Word17Core
import Pack17Grid

noncomputable section
namespace Selection

def Word17Rows (d : Word17Data) (v : ℕ → List Bound17Triple) : Prop :=
  ∀ i, i < 115 → word17Strip d i (v i) = true

/-- Bind all six coefficient families to the samples at their actual
shifts. In particular, the third coordinate uses the sum of the two gaps. -/
structure Word17Binding (d : Word17Data) (w : Dot17Vector)
    (F : ℤ → Dot17Vector) : Prop where
  x : ∀ i < 115, d.x i = pack17Left w (F (dot17Shift i))
  nx : ∀ i < 115, d.nx i = pack17Left w (F (-dot17Shift i))
  nz : ∀ k < 238, d.nz k = pack17Left w (F (-dot17Pair k))
  z : ∀ k < 238, d.z k = pack17Right (F (dot17Pair k))
  y : ∀ j < 215, d.y j = pack17Right (F (dot17Shift j))
  ny : ∀ j < 215, d.ny j = pack17Right (F (-dot17Shift j))

variable {w : Dot17Vector} {F : ℤ → Dot17Vector} {v : ℕ → List Bound17Triple}
    {d : Word17Data}

theorem word17_entry (hr : Word17Rows d v) {i j : ℕ} (hs : Node12Site i j) :
    word17Entry d i j ((v i).getD j (0,0,0)) = true := by
  obtain ⟨hi,hj,hk⟩ := hs
  have h := List.all_eq_true.mp (hr i hi) (j/6) (List.mem_range.mpr (by omega))
  unfold word17Chunk at h
  have h' := List.all_eq_true.mp h (j%6) (List.mem_range.mpr (by omega))
  have hl : j < min 215 (238-i) := by omega
  simpa only [Nat.div_add_mod,if_pos hl] using h'

set_option exponentiation.threshold 2048 in
theorem word17_test {p l r : ℕ} (h : word17Test p l r = true) :
    Pack17Check p l r := by
  let d := pack17Digit pack17Base 1792 l r
  change decide (d ≤ p*10^80+10^80 ∧ p*10^80 ≤ d+10^80) = true at h
  have he := of_decide_eq_true h
  exact he

theorem word17_products (hr : Word17Rows d v) (hb : Word17Binding d w F) :
    Pack17Products (fun j => pack17Left w (F j)) (fun j => pack17Right (F j)) v := by
  intro i j hij
  have h := word17_entry hr hij
  obtain ⟨hi,hj,hk⟩ := hij
  have hk' : i+j < 238 := by omega
  simp only [word17Entry,Bool.and_eq_true,hb.x _ hi,hb.z _ hk',hb.nx _ hi,
    hb.y _ hj,hb.nz _ hk',hb.ny _ hj] at h
  exact ⟨word17_test h.1.1,word17_test h.1.2,word17_test h.2⟩

theorem word17_rounding (hr : Bound17Rows v) (hm : Word17Rows d v)
    (hb : Word17Binding d w F) (hw : Dot17Weights w) (hf : Dot17Columns F) :
    D17Rounding :=
  pack17_rounding hr hw hf (word17_products hm hb)

end Selection
