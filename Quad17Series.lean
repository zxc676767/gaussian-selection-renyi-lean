import Mathlib.Analysis.Complex.CauchyIntegral
import Mathlib.Tactic.GCongr

noncomputable section
open Complex Metric Set MeasureTheory
open scoped NNReal ENNReal
namespace Selection

def quad17Coeff (F : ℂ → ℂ) (n : ℕ) :=
  cauchyPowerSeries F 0 1 n (fun _ => 1)

theorem quad17_coeff {F : ℂ → ℂ} {M : ℝ}
    (hb : ∀ z ∈ sphere (0:ℂ) 1, ‖F z‖ ≤ M) (n : ℕ) :
    ‖quad17Coeff F n‖ ≤ M := by
  have ht (z : ℂ) (hz : z ∈ sphere (0:ℂ) 1) :
      ‖(1 / (z-0))^n • (z-0)⁻¹ • F z‖ ≤ M := by
    have he : ‖z‖ = 1 := by simpa using mem_sphere.mp hz
    simpa only [norm_smul,norm_pow,norm_div,norm_one,sub_zero,norm_inv,he,div_one,
      one_pow,inv_one,one_mul] using hb z hz
  unfold quad17Coeff
  rw [cauchyPowerSeries_apply]
  simpa only [one_mul] using
    circleIntegral.norm_two_pi_i_inv_smul_integral_le_of_norm_le_const zero_le_one ht

theorem quad17_series {F : ℂ → ℂ} (hf : DifferentiableOn ℂ F (closedBall 0 1))
    {x : ℝ} (hx : |x| ≤ 1/2) :
    HasSum (fun n : ℕ => (quad17Coeff F n).re*x^n) (F x).re := by
  have hz : (x:ℂ) ∈ EMetric.ball (0:ℂ) ((1:ℝ≥0):ℝ≥0∞) := by
    rw [Metric.emetric_ball_nnreal,mem_ball_zero_iff,norm_real,Real.norm_eq_abs]
    exact hx.trans_lt (by norm_num)
  have h := (hf.hasFPowerSeriesOnBall (R := 1) (by norm_num)).hasSum hz
  have he (n : ℕ) : cauchyPowerSeries F 0 1 n (fun _ => (x:ℂ)) =
      (x:ℂ)^n * quad17Coeff F n := by
    simp only [quad17Coeff,cauchyPowerSeries,ContinuousMultilinearMap.mkPiRing_apply,
      Fin.prod_const,Finset.card_fin,one_pow,one_smul,smul_eq_mul,one_mul]
  have hh := Complex.reCLM.hasSum h
  simpa only [zero_add,NNReal.coe_one,he,Complex.reCLM_apply,←ofReal_pow,Complex.mul_re,
    ofReal_re,ofReal_im,zero_mul,sub_zero,mul_comm] using hh

def quad17Poly (F : ℂ → ℂ) (N : ℕ) (x : ℝ) :=
  ∑ n ∈ Finset.range N, (quad17Coeff F n).re*x^n

theorem quad17_taylor {F : ℂ → ℂ} {M : ℝ} (hm : 0 ≤ M)
    (hf : DifferentiableOn ℂ F (closedBall 0 1))
    (hb : ∀ z ∈ sphere (0:ℂ) 1, ‖F z‖ ≤ M) (N : ℕ)
    {x : ℝ} (hx : |x| ≤ 1/2) :
    |(F x).re - quad17Poly F N x| ≤ 2*M*(1/2)^N := by
  have h := (hasSum_nat_add_iff' N).mpr (quad17_series hf hx)
  have g := (hasSum_geometric_of_lt_one (r := (1:ℝ)/2) (by norm_num)
    (by norm_num)).mul_left (M*(1/2)^N)
  have ht := h.norm_le_of_bounded g (fun i => by
    rw [Real.norm_eq_abs,abs_mul,_root_.abs_pow]
    have hs := (Complex.abs_re_le_abs _).trans (quad17_coeff hb (i+N))
    refine (mul_le_mul hs (pow_le_pow_left₀ (_root_.abs_nonneg x) hx (i+N))
      (by positivity) hm).trans_eq ?_
    rw [pow_add]
    ring)
  rw [Real.norm_eq_abs] at ht
  refine ht.trans_eq ?_
  norm_num
  ring

end Selection
