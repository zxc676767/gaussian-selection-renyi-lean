import Triad11Margin

noncomputable section
open Real Set Filter
open scoped Topology
namespace Selection

variable {ε : ℝ} {x y t : ℝ}

def triad11Weight (ε t : ℝ) :=
  1-sharp9Kappa*t^2/2-ε*t+triad11Tau*t^3

def triad11WeightD (ε t : ℝ) := -sharp9Kappa*t-ε+3*triad11Tau*t^2

theorem triad11_weightD (ε t : ℝ) :
    HasDerivAt (triad11Weight ε) (triad11WeightD ε t) t := by
  have h := hasDerivAt_id' t
  convert (((((h.pow 2).const_mul sharp9Kappa).div_const 2).const_sub 1).sub
    (h.const_mul ε)).add ((h.pow 3).const_mul triad11Tau) using 1
  unfold triad11WeightD
  norm_num
  ring

theorem triad11_weight (hε : ε ∈ Ioc (0:ℝ) (1/10^5)) (ht : t ∈ Icc (-32/15:ℝ) (32/15)) :
    triad11Weight ε t ∈ Icc 0.75 1.1 ∧ 1-sharp9Kappa*t^2/2 ∈ Icc 0.75 1 := by
  have hk := sharp10_k
  have hp : 0 < sharp9Kappa := by linarith only [hk.1]
  have hs : t^2 ≤ 5 := by
    linarith only [mul_nonneg (sub_nonneg.mpr ht.1) (sub_nonneg.mpr ht.2)]
  have h1 := mul_le_mul hk.2 hs (sq_nonneg t) (by norm_num)
  have h2 := mul_nonneg hp.le (sq_nonneg t)
  have h3 := mul_le_mul_of_nonneg_left ht.1 (sq_nonneg t)
  have h4 := mul_le_mul_of_nonneg_left ht.2 (sq_nonneg t)
  have h5 := mul_le_mul_of_nonneg_left ht.1 hε.1.le
  have h6 := mul_le_mul_of_nonneg_left ht.2 hε.1.le
  unfold triad11Weight triad11Tau
  exact ⟨⟨by linarith only [h1,h3,hs,h6,hε.2],by linarith only [h2,h4,hs,h5,hε.2]⟩,
    ⟨by linarith only [h1],by linarith only [h2]⟩⟩

theorem triad11_weight_ratio (hε : ε ∈ Ioc (0:ℝ) (1/10^5)) (ht : t ∈ Icc (-32/15:ℝ) (32/15)) :
    triad11WeightD ε t / triad11Weight ε t ≤
      sharp9Ratio sharp9Kappa (-t)-ε/2+10*triad11Tau*t^2 := by
  let A := 1-sharp9Kappa*t^2/2
  let B := triad11Weight ε t
  obtain ⟨hB,hA⟩ := triad11_weight hε ht
  have hA' : 0 < A := by unfold A;linarith only [hA.1]
  have hB' : 0 < B := by unfold B;linarith only [hB.1]
  have hl : 0.5 ≤ B*A := by
    unfold B A
    linarith only [mul_le_mul hB.1 hA.1 (by norm_num) hB'.le]
  have hu : B*A ≤ 2 := by
    unfold B A
    linarith only [mul_le_mul hB.2 hA.2 hA'.le (by norm_num)]
  suffices triad11WeightD ε t / B - sharp9Kappa * -t / A ≤
      -ε/2 + 10*triad11Tau*t^2 by
    unfold A B at this
    rw [sharp9Ratio,neg_sq]
    linarith only [this]
  have he : triad11WeightD ε t / B - sharp9Kappa * -t / A =
      (triad11WeightD ε t*A - B*(sharp9Kappa * -t))/(B*A) := by
    field_simp
  rw [he,div_le_iff₀ (mul_pos hB' hA')]
  have hh : triad11WeightD ε t*A - B*(sharp9Kappa * -t) ≤
      -ε + 3*triad11Tau*t^2 := by
    have hk : 0 < sharp9Kappa := by linarith only [sharp10_k.1]
    unfold A B triad11WeightD triad11Weight triad11Tau
    linarith only [mul_nonneg hε.1.le (mul_nonneg hk.le (sq_nonneg t)),mul_nonneg hk.le (pow_nonneg (sq_nonneg t) 2)]
  apply hh.trans
  rw [add_mul]
  apply add_le_add
  · calc
      _ = (-ε/2)*2 := by ring
      _ ≤ _ := mul_le_mul_of_nonpos_left hu (div_nonpos_of_nonpos_of_nonneg
        (neg_nonpos.mpr hε.1.le) (by norm_num))
  · have hk : 3 ≤ 10*(B*A) := (show (3:ℝ) ≤ 10*0.5 by norm_num).trans
      (mul_le_mul_of_nonneg_left hl (by norm_num))
    have htau : 0 ≤ triad11Tau*t^2 := by unfold triad11Tau;positivity
    calc
      _ = 3*(triad11Tau*t^2) := by ring
      _ ≤ _ := mul_le_mul_of_nonneg_right hk htau
      _ = _ := by ring

end Selection
