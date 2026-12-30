import RingBound
import ZoneCert

/-! Real parts and reflection turn the two-sided sums into cosine sums. -/
noncomputable section
open Complex
namespace Selection

def ringTrace (t : ℝ) : ℂ := exp ((t : ℂ)*I)
def ringCosCoeff (R : ℝ) (F : ℂ → ℂ) (k : ℕ) : ℝ :=
  (ringPlus R F k + ringMinus R F k).re

theorem ring_unit (t : ℝ) : ‖ringTrace t‖ = 1 := by
  exact norm_exp_ofReal_mul_I t

theorem ring_reflect (t : ℝ) : ringTrace (-t) = (ringTrace t)⁻¹ := by
  simp [ringTrace,neg_mul,exp_neg]

theorem ring_cos (k : ℕ) (t : ℝ) :
    ringTrace t^k + (ringTrace t)⁻¹^k = 2*(Real.cos ((k:ℝ)*t) : ℂ) := by
  rw [ofReal_cos,Complex.cos,ofReal_mul,ofReal_natCast,neg_mul,mul_assoc,exp_neg,
    exp_nat_mul,inv_pow,ringTrace]
  ring

theorem ring_cos_term (k : ℕ) (t : ℝ) (a b : ℂ) :
    ((ringTrace t^k*a + (ringTrace t)⁻¹^k*b) +
    (ringTrace (-t)^k*a + (ringTrace (-t))⁻¹^k*b)).re =
    2 * ((a+b).re*Real.cos ((k:ℝ)*t)) := by
  rw [ring_reflect,inv_inv]
  have h (z : ℂ) : (z^k*a + z⁻¹^k*b) + (z⁻¹^k*a + z^k*b) =
      (z^k+z⁻¹^k)*(a+b) := by ring
  rw [h,ring_cos]
  change (((2:ℝ) : ℂ) * (Real.cos ((k:ℝ)*t) : ℂ) * (a+b)).re = _
  rw [← ofReal_mul,mul_re,ofReal_re,ofReal_im]
  ring

theorem ring_cos_sum (R : ℝ) (F : ℂ → ℂ) (n : ℕ) (t : ℝ) :
    (ringPoly R F n (ringTrace t) + ringPoly R F n (ringTrace (-t))).re =
      2*zoneCosFit (n+1) (ringCosCoeff R F) t := by
  unfold ringPoly zoneCosFit
  rw [← Finset.sum_add_distrib,re_sum,Finset.mul_sum]
  exact Finset.sum_congr rfl fun k _ => ring_cos_term k t _ _

theorem RingAnalytic.cos_fit {R A : ℝ} {F : ℂ → ℂ} (hf : RingAnalytic R A F)
    {B : ℝ → ℝ} (hb : ∀ t, (F (ringTrace t)).re = B (3*Real.cos t)) (n : ℕ) (t : ℝ) :
    |zoneCosFit (n+1) (ringCosCoeff R F) t - B (3*Real.cos t)| ≤ 2*A/R^n/(R-1) := by
  have h (s : ℝ) := (abs_re_le_abs _).trans (hf.bound_error (ring_unit s) n)
  have h1 := h t
  have h2 := h (-t)
  rw [sub_re,hb,abs_le] at h1
  rw [sub_re,hb,Real.cos_neg,abs_le] at h2
  have he := ring_cos_sum R F n t
  rw [add_re] at he
  rw [abs_le]
  constructor <;> linarith only [h1.1,h1.2,h2.1,h2.2,he]

def ZoneRing (B : ℝ → ℝ) : Prop :=
  ∃ F : ℂ → ℂ, RingAnalytic (3/2) (10^40) F ∧ ∀ t, (F (ringTrace t)).re = B (3*Real.cos t)

theorem ZoneRing.fit {B : ℝ → ℝ} (h : ZoneRing B) :
    ∃ a : ℕ → ℝ, ∀ t, |zoneCosFit 384 a t - B (3*Real.cos t)| ≤ zoneTol := by
  obtain ⟨F,hf,hb⟩ := h
  refine ⟨ringCosCoeff (3/2) F,fun t => (hf.cos_fit hb 383 t).trans_eq ?_⟩
  norm_num [zoneTol]

end Selection
