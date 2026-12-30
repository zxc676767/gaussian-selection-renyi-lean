import Curve10Down

/-! Sharpening the positive-offset bound at both ends of a price interval. -/
noncomputable section
open Real Set
namespace Selection
variable {m β k t d : ℝ}

theorem curve10_ref_log {x : ℝ} (hx : 0 < x) :
    2*x/(2.02+0.92*x) < log (1+x) := by
  let f := fun u : ℝ => log (1+u) - 2*u/(2.02+0.92*u)
  have hd (u : ℝ) (hu : 0 ≤ u) := (((hasDerivAt_id' u).const_add 1).log
    (show (1:ℝ)+u ≠ 0 by positivity)).sub (((hasDerivAt_id' u).const_mul 2).div
      (((hasDerivAt_id' u).const_mul 0.92).const_add 2.02)
      (show (2.02:ℝ)+0.92*u ≠ 0 by positivity))
  have hm : StrictMonoOn f (Icc 0 x) := by
    apply strictMonoOn_of_deriv_pos (convex_Icc _ _)
      (fun s hs => (hd s hs.1).continuousAt.continuousWithinAt)
    rw [interior_Icc]
    intro s hs
    have hp := hs.1
    rw [(hd s hp.le).deriv]
    field_simp
    linarith only [sq_nonneg (s-0.2),sq_nonneg s,hp]
  have h := hm (left_mem_Icc.mpr hx.le) (right_mem_Icc.mpr hx.le) hx
  simpa [f,sub_pos] using h

theorem curve10_ref_affine_end (_hb : 0 < β) (hb0 : β ≤ 1/70)
    (hm : 6.14 ≤ m) (h : β*m^2 ≤ 1.11) :
    (0.5*m^2+0.407*m-2.509)*(2.02+0.92*β*m*(m-2.6)) ≤ 2*m*(m-2.6) := by
  have hp : 0 < m := by linarith
  have hk : 0 ≤ 0.5*m^2+0.407*m-2.509 := by
    linarith only [hm,pow_le_pow_left₀ (by norm_num : (0:ℝ) ≤ 6.14) hm 2]
  have ht : 0 ≤ m-2.6 := by linarith only [hm]
  rcases le_total m 8.82 with h10|h10
  · have h1 := mul_le_mul_of_nonneg_right hb0 (mul_nonneg hk (mul_nonneg hp.le ht))
    have hr : m-6.14 ≤ 2.68 := by linarith only [h10]
    have h2 := sub_nonneg.mpr hm
    linarith only [h1,hr,h2,mul_le_mul_of_nonneg_right hr h2,
      mul_le_mul_of_nonneg_right hr (sq_nonneg (m-6.14)),
      mul_le_mul_of_nonneg_right hr (pow_nonneg h2 3)]
  apply le_of_mul_le_mul_left _ hp
  have hr := mul_le_mul_of_nonneg_right h (mul_nonneg hk ht)
  have h2 := sub_nonneg.mpr h10
  linarith only [hr,h2,sq_nonneg (m-8.82),pow_nonneg h2 3]

theorem curve10_ref_affine (hb : 0 < β) (hb0 : β ≤ 1/70)
    (hm : 6.14 ≤ m) (hd : 0 ≤ d) (h3 : d ≤ 2.6)
    (h : β*m^2 ≤ 1.11)
    (hk : k ≤ 0.5*m^2+(0.875-0.18*d)*m-0.965*d) :
    β*k < log (1+β*(m-d)*m) := by
  have hp : 0 < m := by linarith only [hm]
  have ht : 0 < m-d := by linarith only [hm,h3]
  have hz : 0 < β*(m-d)*m := by positivity
  apply lt_of_le_of_lt _ (curve10_ref_log hz)
  rw [le_div_iff₀ (by positivity)]
  have h1 : k*(2.02+0.92*β*m*(m-d)) ≤ 2*m*(m-d) := by
    have h0 : 0.5*m^2+0.875*m ≤ 0.644*m^2 := by
      linarith only [mul_le_mul_of_nonneg_right hm hp.le,hp]
    have hL : (0.5*m^2+0.875*m)*(2.02+0.92*β*m*m) ≤ 2*m^2 := by
      have ht' := mul_le_mul h0 (show 2.02+0.92*β*m*m ≤ 3.042 by linarith only [h])
        (by positivity) (by positivity)
      linarith only [ht',sq_nonneg m]
    have hR := curve10_ref_affine_end hb hb0 hm h
    have h2 : 0 ≤ 2.02+0.92*β*m*(m-d) := by positivity
    have h3' := sub_nonneg.mpr h3
    have hu : 0 ≤ (0.18*m+0.965)*β*m := by positivity
    linarith only [mul_le_mul_of_nonneg_right hk h2,
      mul_le_mul_of_nonneg_right hL h3',mul_le_mul_of_nonneg_right hR hd,
      mul_nonneg hu (mul_nonneg hd h3')]
  linarith only [mul_le_mul_of_nonneg_left h1 hb.le]

theorem curve10_ref_affine_low (hb : 0 < β) (hb0 : β ≤ 1/70)
    (hm : 5 ≤ m) (hu : m ≤ 6.14) (hd : 0 ≤ d) (h3 : d ≤ 5/4)
    (hk : k ≤ 0.5*m^2+(0.875-0.18*d)*m) :
    β*k < log (1+β*(m-d)*m) := by
  have hp : 0 < m := by linarith only [hm]
  have ht : 0 < m-d := by linarith only [hm,h3]
  have hz : 0 < β*(m-d)*m := by positivity
  apply lt_of_le_of_lt _ (curve10_ref_log hz)
  rw [le_div_iff₀ (by positivity)]
  have h1 : k*(2.02+0.92*β*m*(m-d)) ≤ 2*m*(m-d) := by
    have h0 : 0.5*m^2+0.875*m ≤ 0.675*m^2 := by
      linarith only [mul_le_mul_of_nonneg_right hm hp.le,hp]
    have hL : (0.5*m^2+0.875*m)*(2.02+0.92*β*m*m) ≤ 2*m^2 := by
      have hh : β*m^2 ≤ 0.54 := by
        linarith only [mul_le_mul_of_nonneg_left (pow_le_pow_left₀ hp.le hu 2) hb.le,hb0]
      have ht' := mul_le_mul h0 (show 2.02+0.92*β*m*m ≤ 2.52 by linarith only [hh])
        (by positivity) (by positivity)
      linarith only [ht',sq_nonneg m]
    have hR : (0.5*m^2+0.65*m)*(2.02+0.92*β*m*(m-1.25)) ≤ 2*m*(m-1.25) := by
      have hr : m-5 ≤ 1.14 := by linarith only [hu]
      have h2 := sub_nonneg.mpr hm
      have ht' : 0 ≤ m-1.25 := by linarith only [hm]
      have h1 := mul_le_mul_of_nonneg_right hb0
        (show 0 ≤ (0.5*m^2+0.65*m)*(m*(m-1.25)) by positivity)
      linarith only [h1,hr,h2,mul_le_mul_of_nonneg_right hr h2,
        mul_le_mul_of_nonneg_right hr (sq_nonneg (m-5)),
        mul_le_mul_of_nonneg_right hr (pow_nonneg h2 3)]
    have h2 : 0 ≤ 2.02+0.92*β*m*(m-d) := by positivity
    have h3' := sub_nonneg.mpr h3
    have hu : 0 ≤ (0.18*m)*β*m := by positivity
    linarith only [mul_le_mul_of_nonneg_right hk h2,
      mul_le_mul_of_nonneg_right hL h3',mul_le_mul_of_nonneg_right hR hd,
      mul_nonneg hu (mul_nonneg hd h3')]
  linarith only [mul_le_mul_of_nonneg_left h1 hb.le]

end Selection
