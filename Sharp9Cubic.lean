import Sharp9Diagonal

/-! A cubic projection of the reverse hazard against the weight
φ² Φ yields a one-sided enclosure for the exact tilt. -/
noncomputable section
open Real MeasureTheory Set Filter
open scoped Topology
namespace Selection
variable {n k : ℕ} {p v : Fin n → ℝ} {x y z κ β α : ℝ}

open ProbabilityTheory

theorem sharp9_a_rec (k : ℕ) :
    (∫ x, sharp9A (k+2) x) = ((k:ℝ)+1)/3*(∫ x, sharp9A k x) := by
  have ha := (sharp9A_integrable k).const_mul ((k:ℝ)+1)
  have hb := (sharp9A_integrable (k+2)).const_mul 3
  have h := sharp9_zero (sharp9A_integrable (k+1))
    (g := fun x => ((k:ℝ)+1)*sharp9A k x - 3*sharp9A (k+2) x)
    (ha.sub' hb) (by
      intro t
      unfold sharp9A
      convert ((hasDerivAt_id' t).pow (k+1)).mul ((standardPDF_deriv t).pow 3) using 1
      simp only [Nat.add_sub_cancel,Nat.cast_add,Nat.cast_one]
      ring)
  rw [integral_sub ha hb,integral_mul_left,integral_mul_left] at h
  linarith only [h]

theorem sharp9_cubic_square :
    67673/30000*(∫ x, sharp9A 0 x) - 74101/80000*(∫ x, sharp9B 0 x) ≤
    (∫ x, sharp9W x) := by
  have h0 := (sharp9A_integrable 0).const_mul (-1.60:ℝ)
  have h1 := (sharp9A_integrable 1).const_mul (1.26:ℝ)
  have h2 := (sharp9A_integrable 2).const_mul (-0.22:ℝ)
  have h3 := (sharp9A_integrable 3).const_mul (-0.02:ℝ)
  have h4 := (sharp9B_integrable 0).const_mul (0.64:ℝ)
  have h5 := (sharp9B_integrable 1).const_mul (-1.008:ℝ)
  have h6 := (sharp9B_integrable 2).const_mul (0.5729:ℝ)
  have h7 := (sharp9B_integrable 3).const_mul (-0.1226:ℝ)
  have h8 := (sharp9B_integrable 4).const_mul (-0.0005:ℝ)
  have h9 := (sharp9B_integrable 5).const_mul (0.0022:ℝ)
  have h10 := (sharp9B_integrable 6).const_mul (0.0001:ℝ)
  have h : 0 ≤ ∫ x, sharp9W x
      + (-1.60:ℝ)*sharp9A 0 x + (1.26:ℝ)*sharp9A 1 x + (-0.22:ℝ)*sharp9A 2 x
      + (-0.02:ℝ)*sharp9A 3 x + (0.64:ℝ)*sharp9B 0 x + (-1.008:ℝ)*sharp9B 1 x
      + (0.5729:ℝ)*sharp9B 2 x + (-0.1226:ℝ)*sharp9B 3 x + (-0.0005:ℝ)*sharp9B 4 x
      + (0.0022:ℝ)*sharp9B 5 x + (0.0001:ℝ)*sharp9B 6 x := by
    apply integral_nonneg
    intro x
    have hp := mul_nonneg
      (mul_nonneg (sq_nonneg (gaussianPDFReal 0 1 x)) (gaussianPhi_pos x).le)
      (sq_nonneg (gaussianOmega x - (0.8-0.63*x+0.11*x^2+0.01*x^3)))
    simp only [Pi.zero_apply,sharp9W,sharp9A,sharp9B]
    convert hp using 1
    rw [← gaussianPhi_mul_omega]
    ring
  have a0 := sharp9W_integrable.add'' h0
  have a1 := a0.add'' h1
  have a2 := a1.add'' h2
  have a3 := a2.add'' h3
  have a4 := a3.add'' h4
  have a5 := a4.add'' h5
  have a6 := a5.add'' h6
  have a7 := a6.add'' h7
  have a8 := a7.add'' h8
  have a9 := a8.add'' h9
  rw [integral_add a9 h10, integral_add a8 h9,
    integral_add a7 h8, integral_add a6 h7,
    integral_add a5 h6, integral_add a4 h5,
    integral_add a3 h4, integral_add a2 h3,
    integral_add a1 h2, integral_add a0 h1,
    integral_add sharp9W_integrable h0] at h
  simp only [integral_mul_left] at h
  rw [sharp9_b_rec 4,sharp9_b_rec 3,sharp9_b_rec 2,sharp9_b_rec 1,sharp9_b_rec 0,
    sharp9_b1,sharp9_a_rec 3,sharp9_a_rec 2,sharp9_a_rec 1,sharp9_a2,sharp9_a1] at h
  norm_num at h
  linarith only [h]

theorem sharp9_cubic_kappa : sharp9Kappa < 0.0828 := by
  have hs : 1.73205 ≤ √(3:ℝ) := by
    nlinarith only [sq_sqrt (by norm_num : (0:ℝ) ≤ 3),sqrt_nonneg (3:ℝ)]
  have hs' : √(3:ℝ) ≤ 1.732051 := by nlinarith only [sq_sqrt (by norm_num : (0:ℝ) ≤ 3)]
  have ht : 1.772453 ≤ √π := by nlinarith only [sq_sqrt pi_pos.le,sqrt_nonneg π,pi_gt_d6]
  have hA : 0.091888 ≤ ∫ x, sharp9A 0 x := by
    rw [sharp9_a0,le_div_iff₀ (by positivity)]
    linarith only [mul_le_mul pi_lt_d6.le hs' (sqrt_nonneg _) (by norm_num)]
  have hB : 3/(4*√π) ≤ 0.423143 := by
    rw [div_le_iff₀ (by positivity)]
    linarith only [ht]
  have hC : 9/(4*π*√3) ≤ 0.4135 := by
    rw [div_le_iff₀ (by positivity)]
    linarith only [mul_le_mul pi_gt_d6.le hs (by norm_num) pi_pos.le]
  have hW := sharp9_cubic_square
  rw [sharp9_b0,show 1/(4*√π) = (3/(4*√π))/3 by ring] at hW
  have hG : 2*(1-(triadOrder-1))-1 ≤ 0.539602 := by linarith only [triad_interval.1]
  have hD : 0.58658 < (6*(∫ x, sharp9W x)-(3/(4*√π))/2)/(3/(4*√π)) := by
    rw [lt_div_iff₀ (by positivity)]
    linarith only [hA,hB,hW]
  unfold sharp9Kappa sharp9Tune
  linarith only [hD,mul_le_mul hG hC (by positivity) (by norm_num)]

end Selection
