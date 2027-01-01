import Half17Phi
import Word17Connect

noncomputable section
namespace Selection

def half17Fill (G : ℤ → Dot17Vector) (j : ℤ) (k i : ℕ) : ℕ :=
  if k < 14 then G j k i else 10^36 - G (-j) (27-k) (63-i)

def Half17Columns (G : ℤ → Dot17Vector) : Prop :=
  (∀ i < 215, Half17Phi (G (dot17Shift i)) (chart12Coord i) ∧
    Half17Phi (G (-dot17Shift i)) (-chart12Coord i)) ∧
  (∀ k < 238, Half17Phi (G (dot17Pair k)) ((dot17Pair k:ℝ)/192) ∧
    Half17Phi (G (-dot17Pair k)) (-((dot17Pair k:ℝ)/192)))

variable {G : ℤ → Dot17Vector} {j : ℤ} {a : ℝ}

theorem half17_le {u : Dot17Vector} (h : Half17Phi u a) {k i : ℕ} (hk : k < 14)
    (hi : i < 64) : u k i ≤ 10^36 := by
  have he := (h k hk i hi).1
  rw [dot17Factor,div_le_iff₀ (by norm_num),one_mul] at he
  exact_mod_cast he

theorem half17_lift (h : Half17Phi (G j) a) : Half17Phi (half17Fill G j) a := by
  intro k hk i hi
  simpa only [half17Fill,if_pos hk] using h k hk i hi

theorem half17_fill (h : Half17Phi (G j) a ∧ Half17Phi (G (-j)) (-a)) :
    Dot17Phi (half17Fill G j) a ∧ Dot17Phi (half17Fill G (-j)) (-a) := by
  apply half17_pair (half17_lift h.1) (half17_lift h.2)
  intro k hk i hi
  by_cases hl : k < 14
  · have h' : ¬27-k < 14 := by omega
    rw [half17Fill,half17Fill,if_pos hl,if_neg h',neg_neg,show 27-(27-k) = k by omega,
      show 63-(63-i) = i by omega,Nat.add_sub_of_le (half17_le h.1 hl hi)]
  have h' : 27-k < 14 := by omega
  rw [half17Fill,half17Fill,if_neg hl,if_pos h',
    Nat.sub_add_cancel (half17_le h.2 h' (show 63-i < 64 by omega))]

theorem half17_columns (h : Half17Columns G) : Dot17Columns (half17Fill G) :=
  ⟨fun _ hi => half17_fill (h.1 _ hi),fun _ hk => half17_fill (h.2 _ hk)⟩

/-- The only CDF errors to check directly are on the first 14 intervals.
The same reflected samples must be used for the integer products. -/
theorem half17_rounding {d : Word17Data} {v : ℕ → List Bound17Triple} {w : Dot17Vector}
    (hr : Bound17Rows v) (hm : Word17Rows d v)
    (hb : Word17Binding d w (half17Fill G)) (hw : Dot17Weights w)
    (hg : Half17Columns G) : D17Rounding :=
  word17_rounding hr hm hb hw (half17_columns hg)

end Selection
