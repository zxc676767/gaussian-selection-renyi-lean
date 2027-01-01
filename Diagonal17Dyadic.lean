import Diagonal17Barrier
import D17Real

noncomputable section
open Real Set
namespace Selection

variable {a b r t x y M : ℝ}
set_option maxHeartbeats 1200000

theorem d17_top_mass (hx : 0 < x) (hy : 0 < y) :
    1/3 ≤ min12A x y ∧ min12A x y ≤ 1 := by
  have h := d17_total (tri8Prices x y)
  rw [Fin.sum_univ_three,show tri8Prices x y 0 = x by rfl,
    show tri8Prices x y 1 = 0 by rfl,show tri8Prices x y 2 = -y by rfl] at h
  obtain ⟨h₁,h₂,h₃⟩ := min12_labels_explicit x y
  rw [h₁,h₂,h₃] at h
  obtain ⟨hc,hb,ha,_⟩ := min12_ordered hx hy
  constructor <;> linarith only [h,ha,hb,hc]

/-- One positive normalizer controls both endpoint power gaps from above
and every intermediate power gap from below. -/
theorem d17_gap_factor (hb : 0 < b) (hba : b < a) (ha : 1/3 ≤ a) (ha' : a ≤ 1)
    (hr : 0 < r) (hr' : 2*r ≤ 1) (ht : t ∈ Icc r (2*r)) :
    ∃ z : ℝ, 0 < z ∧ a^r-b^r ≤ 2*z ∧ a^(2*r)-b^(2*r) ≤ 2*z ∧ z ≤ a^t-b^t := by
  have hap := hb.trans hba
  have hg := Real.rpow_lt_rpow hb.le hba hr
  have hp := Real.rpow_pos_of_pos hap r
  have hsq : a^(2*r) = a^r * a^r := by rw [two_mul, Real.rpow_add hap]
  have hsq' : b^(2*r) = b^r * b^r := by rw [two_mul, Real.rpow_add hb]
  have hl : 1/2 ≤ a^r := by
    have he := Real.rpow_le_rpow_of_exponent_ge hap ha' hr'
    rw [Real.rpow_one,hsq] at he
    by_contra! h
    have hn := mul_pos (sub_pos.mpr h) (show 0 < 1/2+a^r by positivity)
    linarith only [hn,he,ha]
  have hpos := sub_pos.mpr hg
  refine ⟨a^r * (a^r-b^r),mul_pos hp hpos,?_,?_,?_⟩
  · linarith only [mul_le_mul_of_nonneg_right hl hpos.le]
  · rw [hsq,hsq']
    linarith only [sq_nonneg (a^r-b^r)]
  have hsub : 0 ≤ t-r := sub_nonneg.mpr ht.1
  have hpow := Real.rpow_le_rpow_of_exponent_ge hap ha' (show t-r ≤ r by linarith only [ht.2])
  have hdiff := Real.rpow_le_rpow hb.le hba.le hsub
  have hae : a^t = a^(t-r)*a^r := by rw [← Real.rpow_add hap, sub_add_cancel]
  have hbe : b^t = b^(t-r)*b^r := by rw [← Real.rpow_add hb, sub_add_cancel]
  rw [hae,hbe]
  linarith only [mul_le_mul_of_nonneg_right hpow hpos.le,
    mul_le_mul_of_nonneg_right hdiff (Real.rpow_pos_of_pos hb r).le]

/-- Quantitative dyadic endpoint principle on the entire positive quadrant,
independent of the grid or any numerical certificate. -/
theorem d17_dyadic (hx : 0 < x) (hy : 0 < y) (hr : 0 < r) (hr' : 2*r ≤ 1)
    (ht : t ∈ Icc r (2*r)) (hM : 0 ≤ M)
    (h1 : M < d16Kernel x y r) (h2 : M < d16Kernel x y (2*r)) :
    M/2 < d16Kernel x y t := by
  obtain ⟨hc,hb,ha,_⟩ := min12_ordered hx hy
  obtain ⟨hu,hv⟩ := d17_top_mass hx hy
  obtain ⟨z,hz,h3,h4,h5⟩ := d17_gap_factor (hc.trans hb) ha hu hv hr hr' ht
  let P := M/(2*z)
  have hp : 0 ≤ P := div_nonneg hM (by positivity)
  have hm : P*(2*z) = M := div_mul_cancel₀ M (by positivity)
  have hlow : M/2 ≤ P*(min12A x y ^ t - min12B x y ^ t) := by
    linarith only [hm,mul_le_mul_of_nonneg_left h5 hp]
  apply hlow.trans_lt
  have h := d17_kernel_barrier (P := P) (Q := 0) hx hy hr hr' ht
  simp only [zero_mul,add_zero] at h
  exact h ((mul_le_mul_of_nonneg_left h3 hp).trans_lt (hm.trans_lt h1))
    ((mul_le_mul_of_nonneg_left h4 hp).trans_lt (hm.trans_lt h2))

end Selection
