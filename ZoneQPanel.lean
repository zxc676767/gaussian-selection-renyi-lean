import Mathlib.Topology.Algebra.Polynomial
import Mathlib.MeasureTheory.Integral.IntervalIntegral
import Mathlib.Analysis.SpecialFunctions.Pow.Real
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

/-! A single 64-node positive rule. The panel approximation and the
degree-127 exactness refer to the physical coordinate, not the
reference interval. -/
noncomputable section
open MeasureTheory Set
namespace Selection

def ZoneQApprox (f : ℝ → ℝ) (a b : ℝ) : Prop :=
  ∃ P : Polynomial ℝ, P.natDegree ≤ 127 ∧
    ∀ t ∈ Icc a b, |f t - P.eval t| ≤ 2*10^6*(7/2:ℝ)^(-127:ℤ)/(7/2-1)

def ZoneQPanel (a b : ℝ) (w x : Fin 64 → ℝ) : Prop :=
  a < b ∧ b-a ≤ 3/2 ∧ (∀ j, 0 ≤ w j) ∧ (∀ j, x j ∈ Icc a b) ∧
    ∀ P : Polynomial ℝ, P.natDegree ≤ 127 →
      (∑ j, w j * P.eval (x j)) = ∫ t in Ioc a b, P.eval t

def zoneQPanelTol : ℝ := 2*10^6*(7/2:ℝ)^(-127:ℤ)/(7/2-1)

variable {a b : ℝ} {w x : Fin 64 → ℝ}

theorem zoneQ_weights (hp : ZoneQPanel a b w x) : (∑ j, w j) = b-a := by
  have h := hp.2.2.2.2 1 (by simp)
  simp only [Polynomial.eval_one,mul_one] at h
  rwa [← intervalIntegral.integral_of_le hp.1.le,intervalIntegral.integral_const,
    smul_eq_mul,mul_one] at h

theorem zoneQ_panel_error {f : ℝ → ℝ} (hf : Integrable f)
    (hp : ZoneQPanel a b w x) (ha : ZoneQApprox f a b) :
    |(∑ j, w j * f (x j)) - (∫ t in a..b, f t)| ≤ 2*(b-a)*zoneQPanelTol := by
  obtain ⟨P,hdeg,hfit⟩ := ha
  have hsum : |(∑ j, w j * f (x j)) - (∑ j, w j * P.eval (x j))| ≤
      (b-a)*zoneQPanelTol := by
    rw [← Finset.sum_sub_distrib,← zoneQ_weights hp,Finset.sum_mul]
    apply (Finset.abs_sum_le_sum_abs _ _).trans
    refine Finset.sum_le_sum fun j _ => ?_
    rw [← mul_sub,abs_mul,abs_of_nonneg (hp.2.2.1 j)]
    exact mul_le_mul_of_nonneg_left (hfit _ (hp.2.2.2.1 j)) (hp.2.2.1 j)
  have hi : ‖∫ t in a..b, f t - P.eval t‖ ≤ zoneQPanelTol * |b-a| := by
    apply intervalIntegral.norm_integral_le_of_norm_le_const
    intro t ht
    rw [uIoc_of_le hp.1.le] at ht
    rw [Real.norm_eq_abs]
    exact hfit t ⟨ht.1.le,ht.2⟩
  rw [Real.norm_eq_abs,abs_of_nonneg (sub_nonneg.mpr hp.1.le),
    intervalIntegral.integral_sub hf.intervalIntegrable (P.continuous.intervalIntegrable a b)] at hi
  rw [hp.2.2.2.2 P hdeg,← intervalIntegral.integral_of_le hp.1.le] at hsum
  apply (abs_sub_le _ (∫ t in a..b, P.eval t) _).trans
  rw [abs_sub_comm (∫ t in a..b, P.eval t)]
  linarith only [hsum,hi]

end Selection
