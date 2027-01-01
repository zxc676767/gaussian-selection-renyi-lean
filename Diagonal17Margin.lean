import D17Reduction

noncomputable section
open Finset Set
namespace Selection
set_option maxHeartbeats 1400000

/-- Retain a positive absolute margin after both interpolation steps. -/
theorem d17_deviation {X : ℝ} (hx : 0.0000044 ≤ X) :
    0.00000014 + ∑ i ∈ circle12Idx, circle12w i *
      (0.00000014 + 0.162*X + (1 + 0.162)*((circle12r i-1)*X)) < X - 0.00000037 := by
  have h0 : 0 ≤ X := by linarith
  have hs := mul_le_mul_of_nonneg_right circle12_w_sum
    (show 0 ≤ 0.00000014 + 0.162*X by positivity)
  have hi := circle12_weighted h0
  simp_rw [mul_add (circle12w _) (_ + _) _,mul_left_comm (circle12w _) (1+0.162:ℝ)]
  rw [Finset.sum_add_distrib,←Finset.sum_mul,←Finset.mul_sum]
  linarith only [hs,hi,hx]

theorem d17_plane {u v a : ℝ} (hu : |u| ≤ 1/2) (hv : |v| ≤ 1/2)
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
    0.00000037 < a := by
  let X := g 11 11
  have hX : 0.0000044 ≤ X := (hb 11 circle12_zero).1
  have hdev : ‖col u - X‖ < X - 0.00000037 := by
    refine lt_of_le_of_lt (circle12_shift hu hc (by linarith only [hX])
      (hb 11 circle12_zero).2 ?_) (d17_deviation hX)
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

theorem d17_margin {G : ℝ → ℝ → ℝ} {F : ℂ → ℂ → ℂ} {d : Bool}
    (he : Chart12Extends G F) (hg : Diag17Enclosed d (chart12Table G))
    {x y : ℝ} (hx : x ∈ Ioc (0:ℝ) (23/12))
    (hy : y ∈ Ioc (0:ℝ) 4) (hs : x+y < 4) : 0.00000037 < G x y := by
  let a := chart12Center x
  let b := chart12Center y
  have hab : Node12Center a b := chart12_small hx hy hs
  have h0 := node12_site hab circle12_zero circle12_zero
  have h1 := chart12_coord_left (show a+11 ≤ 114 from Nat.le_of_lt_succ h0.1)
  have h2 := chart12_coord (show b+11 ≤ 214 from Nat.le_of_lt_succ h0.2.1)
  have hx' : x ∈ Icc (-0.25:ℝ) 2.25 := by constructor <;> linarith only [hx.1,hx.2]
  have hy' : y ∈ Icc (-0.25:ℝ) 4.25 := by constructor <;> linarith only [hy.1,hy.2]
  let row := fun i z => F (chart12Coord (a+i)) (chart12Move (chart12Coord (b+11)) z)
  let col := fun z => F (chart12Move (chart12Coord (a+11)) z) y
  let g := fun i j => chart12Table G (a+i) (b+j)
  refine d17_plane (row := row) (col := col) (g := g)
    (chart12_floor hx.1).2 (chart12_floor hy.1).2 ?_
    (chart12_regular he h1 hy').1 ?_ ?_ ?_ ?_ ?_ ?_
  · intro i hi
    have h := node12_site hab hi circle12_zero
    exact (chart12_regular he (chart12_coord_left (Nat.le_of_lt_succ h.1)) h2).2
  · intro i hi j hj
    have h := node12_site hab hi hj
    unfold row
    rw [chart12_knot]
    exact chart12_grid he (Nat.le_of_lt_succ h.1) (Nat.le_of_lt_succ h.2.1)
  · intro i _
    unfold col row b
    rw [chart12_knot,chart12_value]
  · unfold col a
    rw [chart12_value]
    exact (he x hx' y hy').1 (mul_ne_zero (mul_ne_zero hx.1.ne' hy.1.ne')
      (add_pos hx.1 hy.1).ne')
  · exact fun i hi => diag17_bounds hg (node12_site hab hi circle12_zero)
  · exact fun i hi j hj => diag17_horiz hg hab hi hj
  · exact fun i hi => diag17_vert hg hab hi circle12_zero

/-- Conditional on the enclosure for the indicated endpoint. The lower bound
keeps the exact scale of the vanishing factor on the three tie lines. -/
theorem d17_margin_endpoint {d : Bool} (hr : Diag17Enclosed d (chart12Table (d17Fn d)))
    {x y : ℝ} (hx : x ∈ Ioc (0:ℝ) (23/12)) (hy : y ∈ Ioc (0:ℝ) 4)
    (hs : x+y < 4) : 0.00000037 * (x*y*(x+y))^2 < d16Kernel x y (d17Order d) := by
  obtain ⟨_,he⟩ := d17_analytic d
  have hp := d17_margin he hr hx hy hs
  have hz : 0 < (x*y*(x+y))^2 :=
    pow_pos (mul_pos (mul_pos hx.1 hy.1) (add_pos hx.1 hy.1)) _
  unfold d17Fn d17Test at hp
  exact (lt_div_iff₀ hz).mp hp

end Selection
