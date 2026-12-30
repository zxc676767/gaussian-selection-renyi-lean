import Curve9Crest

noncomputable section
open Real Set
namespace Selection
variable {β m t d k r : ℝ}

theorem curve10_affine_end (hb : 0 < β) (hb0 : β ≤ 1/100)
    (hm : 7.3 ≤ m) (h : β*m^2 ≤ 1.11) :
    (0.5*m^2+0.335*m-2.7)*(2+β*m*(m-3)) ≤ 2*m*(m-3) := by
  have hp : 0 < m := by linarith
  have hk : 0 ≤ 0.5*m^2+0.335*m-2.7 := by
    linarith only [hm,pow_le_pow_left₀ (by norm_num : (0:ℝ) ≤ 7.3) hm 2]
  have ht : 0 ≤ m-3 := by linarith only [hm]
  rcases le_total m 10.5 with h10|h10
  · have h1 := mul_le_mul_of_nonneg_right hb0
      (mul_nonneg hk (mul_nonneg hp.le ht))
    have hr : m-7.3 ≤ 3.2 := by linarith only [h10]
    have h2 := sub_nonneg.mpr hm
    linarith only [h1,hr,mul_le_mul_of_nonneg_right hr h2,
      mul_le_mul_of_nonneg_right hr (sq_nonneg (m-7.3)),
      mul_le_mul_of_nonneg_right hr (pow_nonneg h2 3)]
  apply le_of_mul_le_mul_left _ hp
  have hr := mul_le_mul_of_nonneg_right h (mul_nonneg hk ht)
  have h2 := sub_nonneg.mpr h10
  linarith only [hr,h2,sq_nonneg (m-10.5),pow_nonneg h2 3]

theorem curve10_affine (hb : 0 < β) (hb0 : β ≤ 1/100)
    (hm : 5.9 ≤ m) (hd : 0 ≤ d) (h3 : d ≤ 3)
    (hf : 5/4 ≤ d → 7.3 ≤ m) (h : β*m^2 ≤ 1.11)
    (hk : k ≤ 0.5*m^2+(0.875-0.18*d)*m-0.9*d) :
    β*k < log (1+β*(m-d)*m) := by
  have hp : 0 < m := by linarith only [hm]
  have ht : 0 < m-d := by linarith only [hm,h3]
  have hz : 0 < β*(m-d)*m := by positivity
  apply lt_of_le_of_lt _ (localCut_log hz)
  rw [le_div_iff₀ (by positivity)]
  have h1 : k*(2+β*m*(m-d)) ≤ 2*m*(m-d) := by
    rcases le_or_gt 7.3 m with h7|h7
    · have h0 : 0.5*m^2+0.875*m ≤ 0.62*m^2 := by
        linarith only [mul_le_mul_of_nonneg_right h7 hp.le,hp]
      have hL : (0.5*m^2+0.875*m)*(2+β*m*m) ≤ 2*m^2 := by
        have ht' := mul_le_mul h0 (show 2+β*m*m ≤ 3.11 by linarith only [h])
          (by positivity) (by positivity)
        linarith only [ht',sq_nonneg m]
      have hR := curve10_affine_end hb hb0 h7 h
      have h2 : 0 ≤ 2+β*m*(m-d) := by positivity
      have h3' := sub_nonneg.mpr h3
      have hu : 0 ≤ (0.18*m+0.9)*β*m := by positivity
      linarith only [mul_le_mul_of_nonneg_right hk h2,
        mul_le_mul_of_nonneg_right hL h3',mul_le_mul_of_nonneg_right hR hd,
        mul_nonneg hu (mul_nonneg hd h3')]
    have hd' : d ≤ 1.25 := le_of_not_gt fun he => h7.not_le (hf (by linarith only [he]))
    have ht' : 0.788*m ≤ m-d := by linarith only [hm,hd']
    have hw : β*m^2 ≤ 0.533 := by
      linarith only [hb0,mul_le_mul_of_nonneg_left
        (pow_le_pow_left₀ hp.le h7.le 2) hb.le]
    have h0 : k ≤ 0.65*m^2 := by
      linarith only [hk,hd,mul_nonneg hd hp.le,mul_le_mul_of_nonneg_right hm hp.le,hp]
    have h2 := mul_le_mul_of_nonneg_left ht' hp.le
    have hu : 0.65*(2+0.788*(β*m^2)) ≤ 2*0.788 := by linarith only [hw]
    have h4 : 0 ≤ 2-0.65*(β*m^2) := by linarith only [hw]
    linarith only [mul_le_mul_of_nonneg_right h0
      (show 0 ≤ 2+β*m*(m-d) by positivity),
      mul_le_mul_of_nonneg_right h2 h4,mul_le_mul_of_nonneg_right hu (sq_nonneg m)]
  linarith only [mul_le_mul_of_nonneg_left h1 hb.le]

end Selection
