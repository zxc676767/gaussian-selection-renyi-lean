import Circle12Slice

noncomputable section
open Finset
namespace Selection

theorem circle12_weighted {X : ℝ} (hx : 0 ≤ X) :
    ∑ i ∈ circle12Idx, circle12w i * ((circle12r i-1)*X) ≤ 0.162*X := by
  simp_rw [←mul_assoc]
  rw [←Finset.sum_mul]
  exact mul_le_mul_of_nonneg_right circle12_w_inc hx

theorem circle12_deviation {X : ℝ} (hx : 0.0000044 ≤ X) :
    0.00000014 + ∑ i ∈ circle12Idx, circle12w i *
      (0.00000014 + 0.162*X + (1 + 0.162)*((circle12r i-1)*X)) < X := by
  have h0 : 0 ≤ X := by linarith
  have hs := mul_le_mul_of_nonneg_right circle12_w_sum
    (show 0 ≤ 0.00000014 + 0.162*X by positivity)
  have hi := circle12_weighted h0
  simp_rw [mul_add (circle12w _) (_ + _) _,mul_left_comm (circle12w _) (1+0.162:ℝ)]
  rw [Finset.sum_add_distrib,←Finset.sum_mul,←Finset.mul_sum]
  linarith only [hs,hi,hx]

theorem circle12_plane {u v a : ℝ} (hu : |u| ≤ 1/2) (hv : |v| ≤ 1/2)
    {row : ℕ → ℂ → ℂ} {col : ℂ → ℂ} {g : ℕ → ℕ → ℝ}
    (hr : ∀ i ∈ circle12Idx, Circle12Regular (row i))
    (hc : Circle12Regular col)
    (hn : ∀ i ∈ circle12Idx, ∀ j ∈ circle12Idx, row i (circle12Pt j) = g i j)
    (hl : ∀ i ∈ circle12Idx, col (circle12Pt i) = row i v)
    (he : col u = a)
    (hb : ∀ i ∈ circle12Idx, 0.0000044 ≤ g i 11 ∧ g i 11 ≤ 1)
    (hy : ∀ i ∈ circle12Idx, ∀ j ∈ circle12Idx,
      |g i j - g i 11| ≤ (circle12r j - 1)*g i 11)
    (hx : ∀ i ∈ circle12Idx, |g i 11 - g 11 11| ≤ (circle12r i - 1)*g 11 11) :
    0 < a := by
  let X := g 11 11
  have hX : 0.0000044 ≤ X := (hb 11 circle12_zero).1
  have hdev : ‖col u - X‖ < X := by
    refine lt_of_le_of_lt (circle12_shift hu hc (by linarith only [hX])
      (hb 11 circle12_zero).2 ?_) (circle12_deviation hX)
    intro i hi
    have h0 : 0 ≤ g i 11 := by linarith only [(hb i hi).1]
    have hr' : ‖row i v - g i 11‖ ≤ 0.00000014 + 0.162 * g i 11 := by
      refine le_trans (circle12_shift hv (hr i hi) h0 (hb i hi).2 ?_)
        (add_le_add (le_refl _) (circle12_weighted h0))
      intro j hj
      rw [hn i hi j hj,←Complex.ofReal_sub,Complex.norm_real,Real.norm_eq_abs]
      exact hy i hi j hj
    have hdel : |g i 11 - X| ≤ (circle12r i-1)*X := hx i hi
    rw [hl i hi]
    apply (norm_sub_le_norm_sub_add_norm_sub (row i v) (g i 11:ℂ) X).trans
    rw [←Complex.ofReal_sub,Complex.norm_real,Real.norm_eq_abs]
    linarith only [hr',hdel, (le_abs_self (g i 11-X))]
  rw [he,←Complex.ofReal_sub,Complex.norm_real,Real.norm_eq_abs] at hdev
  linarith only [(abs_lt.mp hdev).1]

end Selection
