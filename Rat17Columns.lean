import Rat17Samples

noncomputable section
namespace Selection

def rat17Arg (m : ℤ) := (m:ℚ)/192

def Rat17Band (G : ℤ → Dot17Vector) (m : ℤ) : Prop :=
  Rat17Column (G m) (rat17Arg m) ∧ Rat17Column (G (-m)) (-(rat17Arg m))

def Rat17Columns (G : ℤ → Dot17Vector) : Prop :=
  (∀ i < 215, Rat17Band G (dot17Shift i)) ∧ (∀ k < 238, Rat17Band G (dot17Pair k))

theorem rat17_band {m : ℤ} {G : ℤ → Dot17Vector} (hm : |m| ≤ 960)
    (h : Rat17Band G m) :
    Half17Phi (G m) ((m:ℝ)/192) ∧ Half17Phi (G (-m)) (-((m:ℝ)/192)) := by
  have he : |(rat17Arg m:ℝ)| ≤ 5 := by
    have hb : |(m:ℝ)| ≤ 960 := by exact_mod_cast hm
    rw [rat17Arg,Rat.cast_div,Rat.cast_intCast,Rat.cast_ofNat,abs_div,
      abs_of_pos (by norm_num : (0:ℝ) < 192),div_le_iff₀ (by norm_num)]
    linarith only [hb]
  have hn : |((-(rat17Arg m):ℚ):ℝ)| ≤ 5 := by rw [Rat.cast_neg,abs_neg]; exact he
  have hh := And.intro (rat17_column he h.1) (rat17_column hn h.2)
  simpa only [rat17Arg,Rat.cast_div,Rat.cast_intCast,Rat.cast_ofNat,Rat.cast_neg] using hh

theorem rat17_columns {G : ℤ → Dot17Vector} (h : Rat17Columns G) : Half17Columns G := by
  constructor
  · intro i hi
    have hh := rat17_band (m := dot17Shift i) (by unfold dot17Shift; rw [abs_le]; omega) (h.1 i hi)
    unfold dot17Shift at hh ⊢
    unfold chart12Coord
    push_cast at hh
    exact hh
  intro k hk
  exact rat17_band (by unfold dot17Pair; rw [abs_le]; omega) (h.2 k hk)

/-- A criterion using integer and rational comparisons only. No
Gaussian function value is an input to any of the hypotheses. -/
theorem rat17_rounding {d : Word17Data} {v : ℕ → List Bound17Triple}
    {w : Dot17Vector} {G : ℤ → Dot17Vector}
    (hr : Bound17Rows v) (hm : Word17Rows d v)
    (hb : Word17Binding d w (half17Fill G)) (hw : Rat17Weights w)
    (hg : Rat17Columns G) : D17Rounding :=
  half17_rounding hr hm hb (rat17_weights hw) (rat17_columns hg)

end Selection
