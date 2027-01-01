import Triad12Shift

noncomputable section
open Real Set Filter
open scoped Topology
namespace Selection

set_option maxHeartbeats 2100000
variable {p q y U C z : ℝ}

def triad12Line (z p : ℝ) :=
  triad12G z+p*(0.007*(1+0.4*z)-0.0675*(z/2+z^2/3+z^3/8))

theorem triad12_line_le (hp : 0 < p) (h2 : p ≤ 2) (hz : 0 ≤ z) :
    triad12Line z p ≤ (1+0.007*p)*triad12G ((1-0.0675*p)*z) := by
  have hh : 0 ≤ 3-0.0675*p := by linarith only [h2]
  have h : 0 ≤ (1-0.0675*p)*z := mul_nonneg (by linarith only [h2]) hz
  have hg : 1+0.4*z ≤ triad12G ((1-0.0675*p)*z) := by
    unfold triad12G
    linarith only [mul_le_mul_of_nonneg_right h2 hz,hz,sq_nonneg ((1-0.0675*p)*z),pow_nonneg h 3]
  have ht : triad12G z-0.0675*p*(z/2+z^2/3+z^3/8) ≤ triad12G ((1-0.0675*p)*z) := by
    unfold triad12G
    linarith only [mul_nonneg (sq_nonneg p) (sq_nonneg z),
      mul_nonneg (mul_nonneg (sq_nonneg p) (pow_nonneg hz 3)) hh]
  unfold triad12Line
  linarith only [ht,mul_le_mul_of_nonneg_left hg hp.le]

/-- Clearing the denominator gives a degree-eight polynomial in q, affine in p. -/
def triad12Polynomial (w t p : ℝ) :=
  w^3+t*w^2/2+t^2*w/6+t^3/24+
    p*(0.007*(w^3+0.4*t*w^2)-0.0675*(t*w^2/2+t^2*w/3+t^3/8))

def triad12Con (C p q : ℝ) :=
  triad12Polynomial (C*triad12J q) (0.27*q) p*(1-0.02*q)-triad12J q*(C*triad12J q)^3

theorem triad12_line_scale (w t p : ℝ) (hw : 0 < w) :
    triad12Line (t/w) p*w^3 = triad12Polynomial w t p := by
  unfold triad12Line triad12G triad12Polynomial
  field_simp
  ring

theorem triad12_line_join (hp : 0 < p) (hu : p ≤ U)
    (hl : 0 ≤ triad12Con C 0 q) (hr : 0 ≤ triad12Con C U q) :
    0 ≤ triad12Con C p q := by
  have he : U*triad12Con C p q = (U-p)*triad12Con C 0 q+p*triad12Con C U q := by
    unfold triad12Con triad12Polynomial
    ring
  apply le_of_mul_le_mul_left _ (hp.trans_le hu)
  rw [mul_zero,he]
  exact add_nonneg (mul_nonneg (sub_nonneg.mpr hu) hl) (mul_nonneg hp.le hr)

theorem triad12_line_force (hp : 0 < p) (h2 : p ≤ 2) (hq : 0 < q) (h6 : q ≤ 6)
    (hC : 0 < C) (hs : (1-0.0675*p)*triad12Z C q ≤ 0.27*y)
    (hc : 0 ≤ triad12Con C p q) :
    triad12J q ≤ (1+0.007*p)*triad12G (0.27*y)*(1-0.02*q) := by
  have hw := mul_pos hC (triad12_j_pos hq.le)
  have hz : 0 ≤ triad12Z C q := (div_pos (by positivity) hw).le
  have ht : 0 ≤ (1-0.0675*p)*triad12Z C q := mul_nonneg (by linarith only [h2]) hz
  have hm := (triad12_line_le hp h2 hz).trans
    (mul_le_mul_of_nonneg_left (triad12_g_mono ht hs) (by positivity))
  apply le_trans _ (mul_le_mul_of_nonneg_right hm (by linarith only [h6] : 0 ≤ 1-0.02*q))
  unfold triad12Con at hc
  rw [← triad12_line_scale _ _ _ hw] at hc
  apply le_of_mul_le_mul_right _ (pow_pos hw 3)
  unfold triad12Z
  linarith only [hc]

end Selection
