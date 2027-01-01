import Run18CellSlice

/-! Retain the complex disk from both interpolation steps.
No identification with a real quotient on a tie line is needed. -/
noncomputable section
open Finset Set
namespace Selection
set_option maxHeartbeats 1400000

theorem cell18_deviation {X : ℝ} (hx : 0.0000044 ≤ X) :
    0.0000000912 + ∑ i ∈ circle12Idx, cell18W i *
      (0.0000000912 + 0.1055*X + (1 + 0.1055)*((circle12r i-1)*X)) < X - 0.0000023 := by
  have h0 : 0 ≤ X := by linarith
  have hs := mul_le_mul_of_nonneg_right cell18_sum_w
    (show 0 ≤ 0.0000000912 + 0.1055*X by positivity)
  have hi := cell18_weighted h0
  simp_rw [mul_add (cell18W _) (_ + _) _,mul_left_comm (cell18W _) (1+0.1055:ℝ)]
  rw [Finset.sum_add_distrib,←Finset.sum_mul,←Finset.mul_sum]
  linarith only [hs,hi,hx]

theorem cell18_plane {u v : ℝ} (hu : |u| ≤ 1/2) (hv : |v| ≤ 1/2)
    {row : ℕ → ℂ → ℂ} {col : ℂ → ℂ} {g : ℕ → ℕ → ℝ}
    (hr : ∀ i ∈ circle12Idx, Circle12Regular (row i))
    (hc : Circle12Regular col)
    (hn : ∀ i ∈ circle12Idx, ∀ j ∈ circle12Idx, row i (circle12Pt j) = g i j)
    (hl : ∀ i ∈ circle12Idx, col (circle12Pt i) = row i v)
    (hb : ∀ i ∈ circle12Idx, 0.0000044 ≤ g i 11 ∧ g i 11 ≤ 1)
    (hy : ∀ i ∈ circle12Idx, ∀ j ∈ circle12Idx,
      |g i j - g i 11| ≤ (circle12r j - 1)*g i 11)
    (hx : ∀ i ∈ circle12Idx, |g i 11 - g 11 11| ≤ (circle12r i - 1)*g 11 11) :
    ‖col u - g 11 11‖ < g 11 11 - 0.0000023 := by
  let X := g 11 11
  have hX : 0.0000044 ≤ X := (hb 11 circle12_zero).1
  have hdev : ‖col u - X‖ < X - 0.0000023 := by
    refine lt_of_le_of_lt (cell18_shift hu hc (by linarith only [hX])
      (hb 11 circle12_zero).2 ?_) (cell18_deviation hX)
    intro i hi
    have h0 : 0 ≤ g i 11 := by linarith only [(hb i hi).1]
    have hr' : ‖row i v - g i 11‖ ≤ 0.0000000912 + 0.1055 * g i 11 := by
      refine le_trans (cell18_shift hv (hr i hi) h0 (hb i hi).2 ?_)
        (add_le_add (le_refl _) (cell18_weighted h0))
      intro j hj
      rw [hn i hi j hj,←Complex.ofReal_sub,Complex.norm_real,Real.norm_eq_abs]
      exact hy i hi j hj
    have hdel : |g i 11 - X| ≤ (circle12r i-1)*X := hx i hi
    rw [hl i hi]
    apply (norm_sub_le_norm_sub_add_norm_sub (row i v) (g i 11:ℂ) X).trans
    rw [←Complex.ofReal_sub,Complex.norm_real,Real.norm_eq_abs]
    linarith only [hr',hdel, (le_abs_self (g i 11-X))]
  exact hdev

theorem cell18_re {z : ℂ} {a : ℝ} (hh : ‖z - a‖ < a - 0.0000023) :
    0.0000023 < z.re := by
  have ht : |(z - a).re| ≤ ‖z - a‖ := Complex.abs_re_le_abs _
  have h := ht.trans_lt hh
  rw [Complex.sub_re,Complex.ofReal_re] at h
  linarith only [(abs_lt.mp h).1]

end Selection
