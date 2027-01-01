import Sample18Range

/-! A partial table of actual normal CDF values. The analytic tails
do not use any of the missing batches. -/
noncomputable section
namespace Selection

def sample18Code := fold17Code (fx17Read bind17A)

theorem sample18_left {j i : ℕ} (hj : j ≤ 3552) (hm : j%4 ≠ 0) (hi : i < 64)
    (hc : j < 1664 ∨ 2592 ≤ j) :
    fold17Left (fx17Read bind17A) j i ≤ 10^36 ∧
      Rat17Close (rat17P (fold17Q j i)) (fold17Left (fx17Read bind17A) j i) := by
  unfold fold17Left
  split
  · rename_i hk
    have hs := sample18_prefix j (by omega) hm
    simp only [fx17Row,fx17Block,List.all_eq_true,List.mem_range] at hs
    have hv := hs (i/8) (by omega) (i%8) (by omega)
    rw [Nat.div_add_mod] at hv
    exact fx17_sample hk hi hv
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

theorem sample18_signed {c : ℤ} {i : ℕ} (hj : |c| ≤ 3552) (hm : c%4 ≠ 0) (hi : i < 64)
    (hc : |c| < 1664 ∨ 2592 ≤ |c|) :
    sample18Code c i ≤ 10^36 ∧ Rat17Close (rat17P (fold17Point c i)) (sample18Code c i) := by
  rw [abs_le] at hj
  unfold sample18Code fold17Code
  split
  · rename_i hpos
    rw [abs_of_nonneg hpos] at hc
    rw [show fold17Point c i = fold17Q c.toNat i by
      unfold fold17Point fold17Q
      rw [←Int.cast_natCast,Int.toNat_of_nonneg hpos]]
    exact sample18_left (by omega) (by omega) hi (by omega)
  rename_i hn
  rw [abs_of_neg (lt_of_not_ge hn)] at hc
  have he : fold17Point c i = -fold17Q (-c).toNat (63-i) := by
    unfold fold17Point fold17Q
    rw [(half17_nodes i hi).1,Int.cast_neg,←Int.cast_natCast,
      Int.toNat_of_nonneg (by omega : 0 ≤ -c),Int.cast_neg]
    ring
  rw [he]
  have ht := sample18_left (j := (-c).toNat) (i := 63-i)
    (by omega) (by omega) (by omega) (by omega)
  exact fold17_complement ht.1 ht.2

theorem sample18_real {c : ℤ} {i : ℕ} (hj : |c| ≤ 3552) (hm : c%4 ≠ 0) (hi : i < 64)
    (hc : |c| < 1664 ∨ 2592 ≤ |c|) :
    sample18Code c i ≤ 10^36 ∧
    |gaussianPhi (fold17Point c i) - dot17Factor (sample18Code c i)| ≤
      1/10^57 + 3/(4*10^36) := by
  obtain ⟨h1,h2⟩ := sample18_signed hj hm hi hc
  have ht : |(fold17Point c i:ℝ)| ≤ 20 := by
    have ha := abs_le.mp (quad17_sites_real hi).1
    have hb : |(c:ℝ)| ≤ 3552 := by exact_mod_cast hj
    have he : (fold17Point c i:ℝ) = quad17X i-(c:ℝ)/192 := by
      unfold fold17Point quad17X
      push_cast
      rfl
    rw [he,abs_le]
    constructor <;> linarith only [ha,abs_le.mp hb]
  have hh : |rat17Cdf (fold17Point c i) - dot17Factor (sample18Code c i)| ≤
      3/(4*10^36) := by
    rw [←rat17_cast_p]
    unfold Rat17Close at h2
    unfold dot17Factor
    have hq := (Rat.cast_le (K := ℝ)).mpr h2
    push_cast at hq
    exact hq
  exact ⟨h1,(abs_sub_le _ _ _).trans (add_le_add (rat17_cdf ht) hh)⟩

end Selection
