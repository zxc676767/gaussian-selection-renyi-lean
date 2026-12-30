import Sharp9Powers
import ShortBaseline
import ShortHazard
import MomentZoneDerivative

/-! Analytic bounds for the two non-elementary moments. In particular
a single square controls the precise linear combination required
by the second derivative of the margin. -/
noncomputable section
open Real MeasureTheory Set Filter
open scoped Topology
namespace Selection
variable {n k : ℕ} {p v : Fin n → ℝ} {x y z κ β α : ℝ}

open ProbabilityTheory

theorem sharp9_upper (x : ℝ) :
    gaussianOmega x ≤ gaussianOmega 0 + deriv gaussianOmega 0 * x + x^2/6 := by
  let F := fun x : ℝ => x^2/6 - gaussianOmega x
  let D := fun x : ℝ => x/3 - deriv gaussianOmega x
  have hd (t : ℝ) : HasDerivAt F (D t) t := by
    convert (((hasDerivAt_id' t).pow 2).div_const 6).sub
      (gaussianOmega_deriv t).differentiableAt.hasDerivAt using 1
    unfold D
    norm_num
    ring
  have hm : StrictMono D := by
    apply strictMono_of_deriv_pos
    intro t
    have he := ((hasDerivAt_id' t).div_const 3).sub
      (gaussianOmega_second t).differentiableAt.hasDerivAt
    unfold D
    rw [he.deriv]
    exact sub_pos.mpr (gaussianOmega_second_lt_third t)
  rcases lt_trichotomy 0 x with h|rfl|h
  · obtain ⟨t,ht,he⟩ := exists_hasDerivAt_eq_slope F D h
      (fun t _ => (hd t).continuousAt.continuousWithinAt) (fun t _ => hd t)
    have hh := (lt_div_iff₀ (sub_pos.mpr h)).mp ((hm ht.1).trans_eq he)
    unfold F D at hh
    linarith only [hh]
  · simp
  obtain ⟨t,ht,he⟩ := exists_hasDerivAt_eq_slope F D h
    (fun t _ => (hd t).continuousAt.continuousWithinAt) (fun t _ => hd t)
  have hh := (div_lt_iff₀ (sub_pos.mpr h)).mp (he.symm.trans_lt (hm ht.2))
  unfold F D at hh
  linarith only [hh]

theorem sharp9_bounds :
    0.79*(∫ x, sharp9A 0 x) ≤ (∫ x, sharp9W x) ∧
    (∫ x, sharp9W x) ≤ (0.8+1/18)*(∫ x, sharp9A 0 x) := by
  let d := deriv gaussianOmega 0
  have hp (x : ℝ) : 0 ≤ sharp9A 0 x := by
    simpa [sharp9A] using (pow_nonneg (gaussianPDFReal_pos 0 1 x one_ne_zero).le 3)
  have hw : gaussianOmega 0 ≤ 0.8 := by nlinarith only [short_omega_zero.2]
  constructor
  · have h := integral_mono (((sharp9A_integrable 0).const_mul 0.79).add''
      ((sharp9A_integrable 1).const_mul d)) sharp9W_integrable (by
        intro x
        have hl : 0.79+d*x ≤ gaussianOmega x := by
          unfold d
          linarith only [long_omega_tangent 0 x,short_omega_zero.1]
        simp only [sharp9W,sharp9A,pow_zero,pow_one,one_mul]
        have h := mul_le_mul_of_nonneg_left hl (hp x)
        simp only [sharp9A,pow_zero,one_mul] at h
        linarith only [h])
    rw [integral_add ((sharp9A_integrable 0).const_mul 0.79) ((sharp9A_integrable 1).const_mul d),
      integral_mul_left,integral_mul_left,sharp9_a1] at h
    simpa using h
  have ha := (sharp9A_integrable 0).const_mul 0.8
  have hb := (sharp9A_integrable 1).const_mul d
  have hc := (sharp9A_integrable 2).const_mul (1/6:ℝ)
  have h := integral_mono sharp9W_integrable ((ha.add'' hb).add'' hc) (by
    intro x
    have hl : gaussianOmega x ≤ 0.8+d*x+x^2/6 := by
      unfold d
      linarith only [sharp9_upper x,hw]
    simp only [sharp9W,sharp9A,pow_zero,pow_one,one_mul]
    have h := mul_le_mul_of_nonneg_left hl (hp x)
    simp only [sharp9A,pow_zero,one_mul] at h
    linarith only [h])
  rw [integral_add (ha.add'' hb) hc,integral_add ha hb,integral_mul_left,
    integral_mul_left,integral_mul_left,sharp9_a1,sharp9_a2] at h
  linarith only [h]

theorem sharp9_square :
    2.61*(∫ x, sharp9W x) - 1.358*(∫ x, sharp9A 0 x) ≤ (∫ x, sharp9K x) := by
  have ha := sharp9W_integrable.const_mul 1.74
  have hb := sharp9X_integrable.const_mul (4/3:ℝ)
  have hc := (sharp9A_integrable 0).const_mul 0.7569
  have hd := (sharp9A_integrable 1).const_mul 1.16
  have he := (sharp9A_integrable 2).const_mul (4/9:ℝ)
  have h : 0 ≤ ∫ x, sharp9K x - 1.74*sharp9W x + (4/3)*sharp9X x +
      0.7569*sharp9A 0 x - 1.16*sharp9A 1 x + (4/9)*sharp9A 2 x := by
    apply integral_nonneg
    intro x
    have hp := mul_nonneg (pow_nonneg (gaussianPDFReal_pos 0 1 x one_ne_zero).le 3)
      (sq_nonneg (gaussianOmega x - 0.87 + (2/3)*x))
    simp only [Pi.zero_apply,sharp9K,sharp9X,sharp9W,sharp9A,pow_zero,pow_one,one_mul]
    linarith only [hp]
  have h1 := sharp9K_integrable.sub' ha
  have h2 := h1.add'' hb
  have h3 := h2.add'' hc
  rw [integral_add (h3.sub' hd) he,integral_sub h3 hd,integral_add h2 hc,integral_add h1 hb,
    integral_sub sharp9K_integrable ha,integral_mul_left,integral_mul_left,integral_mul_left,
    integral_mul_left,integral_mul_left,sharp9_x,sharp9_a1,sharp9_a2] at h
  have h0 : 0 ≤ ∫ x, sharp9A 0 x := by rw [sharp9_a0]; positivity
  linarith only [h,h0]

end Selection
