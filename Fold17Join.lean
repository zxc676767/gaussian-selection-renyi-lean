import Fold17Table
import Rat17Final

noncomputable section
namespace Selection

def fold17G (A : ℕ → ℕ → ℕ) (m : ℤ) : Dot17Vector :=
  fun k i => fold17Code A (2592-192*k-m) i

theorem fold17_column {A : ℕ → ℕ → ℕ} (h : Fold17Table A)
    {m : ℤ} (hm : |m| ≤ 960) (hr : m%4 ≠ 0) :
    Rat17Column (fold17G A m) (rat17Arg m) := by
  intro k hk i hi
  rw [abs_le] at hm
  have ha : rat17T k i + rat17Arg m = fold17Point (2592-192*k-m) i := by
    unfold rat17T rat17Arg fold17Point
    push_cast
    ring
  rw [ha]
  exact fold17_signed h (by rw [abs_le]; omega) (by omega) hi

theorem fold17_band {A : ℕ → ℕ → ℕ} (h : Fold17Table A)
    {m : ℤ} (hm : |m| ≤ 960) (hr : m%4 ≠ 0) :
    Rat17Band (fold17G A) m := by
  refine ⟨fold17_column h hm hr,?_⟩
  rw [show -rat17Arg m = rat17Arg (-m) by unfold rat17Arg; rw [Int.cast_neg,neg_div]]
  exact fold17_column h (by rwa [abs_neg]) (by omega)

theorem fold17_columns {A : ℕ → ℕ → ℕ} (h : Fold17Table A) :
    Rat17Columns (fold17G A) := by
  constructor
  · intro i hi
    apply fold17_band h <;> unfold dot17Shift
    · rw [abs_le]
      omega
    omega
  intro k hk
  apply fold17_band h <;> unfold dot17Pair
  · rw [abs_le]
    omega
  omega

theorem fold17_rounding {d : Word17Data} {v : ℕ → List Bound17Triple}
    {w : Dot17Vector} {A : ℕ → ℕ → ℕ}
    (hr : Bound17Rows v) (hm : Word17Rows d v)
    (hb : Word17Binding d w (half17Fill (fold17G A))) (hw : Rat17Weights w)
    (ht : Fold17Table A) : D17Rounding :=
  rat17_rounding hr hm hb hw (fold17_columns ht)

end Selection
