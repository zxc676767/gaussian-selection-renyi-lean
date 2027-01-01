import Fold17Tail

noncomputable section
namespace Selection

/-- A translated evaluation point on the left of the central cell. -/
def fold17Q (j i : ℕ) := (quad17U i:ℚ)/quad17B-(j:ℚ)/192

/-- There are 1,944 positive integers below 2,592 not divisible by four.
Each carries a row with 64 abscissae. -/
def Fold17Table (A : ℕ → ℕ → ℕ) : Prop :=
  ∀ j < 2592, j%4 ≠ 0 → ∀ i < 64,
    A j i ≤ 10^36 ∧ Rat17Close (rat17P (fold17Q j i)) (A j i)

def fold17Left (A : ℕ → ℕ → ℕ) (j i : ℕ) : ℕ :=
  if j < 2592 then A j i else 0

theorem fold17_left {A : ℕ → ℕ → ℕ} (h : Fold17Table A) {j i : ℕ}
    (hj : j ≤ 3552) (hm : j%4 ≠ 0) (hi : i < 64) :
    fold17Left A j i ≤ 10^36 ∧
      Rat17Close (rat17P (fold17Q j i)) (fold17Left A j i) := by
  unfold fold17Left
  split
  · exact h _ ‹_› hm _ hi
  rename_i h'
  have hl : (2592:ℝ) ≤ j := by exact_mod_cast Nat.le_of_not_lt h'
  have hu : (j:ℝ) ≤ 3552 := by exact_mod_cast hj
  have ha := abs_le.mp (quad17_sites_real hi).1
  have he : (fold17Q j i:ℝ) = quad17X i-(j:ℝ)/192 := by
    unfold fold17Q quad17X
    push_cast
    rfl
  refine ⟨Nat.zero_le _,fold17_tail ?_ ?_⟩
  · rw [he]
    linarith only [hl,ha]
  rw [he,abs_le]
  constructor <;> linarith only [hl,hu,ha]

def fold17Code (A : ℕ → ℕ → ℕ) (c : ℤ) (i : ℕ) : ℕ :=
  if 0 ≤ c then fold17Left A c.toNat i else 10^36-fold17Left A (-c).toNat (63-i)

def fold17Point (c : ℤ) (i : ℕ) := (quad17U i:ℚ)/quad17B-(c:ℚ)/192

theorem fold17_signed {A : ℕ → ℕ → ℕ} (h : Fold17Table A) {c : ℤ} {i : ℕ}
    (hj : |c| ≤ 3552) (hm : c%4 ≠ 0) (hi : i < 64) :
    fold17Code A c i ≤ 10^36 ∧
      Rat17Close (rat17P (fold17Point c i)) (fold17Code A c i) := by
  rw [abs_le] at hj
  unfold fold17Code
  split
  · rename_i hc
    rw [show fold17Point c i = fold17Q c.toNat i by
      unfold fold17Point fold17Q
      rw [←Int.cast_natCast,Int.toNat_of_nonneg hc]]
    exact fold17_left h (by omega) (by omega) hi
  rename_i hc
  have he : fold17Point c i = -fold17Q (-c).toNat (63-i) := by
    unfold fold17Point fold17Q
    rw [(half17_nodes i hi).1,Int.cast_neg,←Int.cast_natCast,
      Int.toNat_of_nonneg (by omega : 0 ≤ -c),Int.cast_neg]
    ring
  rw [he]
  have ht := fold17_left (j := (-c).toNat) (i := 63-i) h (by omega) (by omega) (by omega)
  exact fold17_complement ht.1 ht.2

end Selection
