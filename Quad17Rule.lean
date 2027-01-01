import Quad17Series
import Mathlib.Analysis.SpecialFunctions.Integrals

noncomputable section
open Set MeasureTheory
namespace Selection

def quad17Sum (x w : ℕ → ℝ) (f : ℝ → ℝ) :=
  ∑ i ∈ Finset.range 64, w i * f (x i)

def quad17Moment (n : ℕ) : ℝ :=
  ((1/2:ℝ)^(n+1) - (-(1/2:ℝ))^(n+1)) / (n+1)

structure Quad17Rule (x w : ℕ → ℝ) : Prop where
  node : ∀ i < 64, |x i| ≤ 1/2
  weight : ∀ i < 64, |w i| ≤ 1
  test : ∀ n < 128, |quad17Moment n - quad17Sum x w (fun u => u^n)| ≤ 1/10^40

variable {x w : ℕ → ℝ} {F : ℂ → ℂ}

theorem quad17_sum_error (hq : Quad17Rule x w) {f g : ℝ → ℝ} {ε : ℝ}
    (he : ∀ u : ℝ, |u| ≤ 1/2 → |f u - g u| ≤ ε) :
    |quad17Sum x w f - quad17Sum x w g| ≤ 64*ε := by
  rw [quad17Sum,quad17Sum,←Finset.sum_sub_distrib]
  refine (Finset.abs_sum_le_sum_abs _ _).trans ?_
  refine (Finset.sum_le_sum (g := fun _ => ε) (fun i hi => ?_)).trans_eq (by simp)
  rw [←mul_sub,abs_mul]
  have hi' := Finset.mem_range.mp hi
  exact (mul_le_of_le_one_left (abs_nonneg _) (hq.weight _ hi')).trans (he _ (hq.node _ hi'))

theorem quad17_int_error {f g : ℝ → ℝ} {ε : ℝ}
    (hf : IntervalIntegrable f volume (-(1/2)) (1/2))
    (hg : IntervalIntegrable g volume (-(1/2)) (1/2))
    (he : ∀ u : ℝ, |u| ≤ 1/2 → |f u - g u| ≤ ε) :
    |(∫ u in -(1/2)..1/2, f u) - (∫ u in -(1/2)..1/2, g u)| ≤ ε := by
  rw [←intervalIntegral.integral_sub hf hg,←Real.norm_eq_abs]
  refine (intervalIntegral.norm_integral_le_of_norm_le_const (C := ε) ?_).trans_eq (by norm_num)
  intro u hu
  rw [Real.norm_eq_abs]
  rw [uIoc_of_le (by norm_num : -(1/2:ℝ) ≤ 1/2)] at hu
  exact he _ (abs_le.mpr ⟨hu.1.le,hu.2⟩)

theorem quad17_int_poly (F : ℂ → ℂ) :
    (∫ u in -(1/2)..1/2, quad17Poly F 128 u) =
      ∑ n ∈ Finset.range 128, (quad17Coeff F n).re*quad17Moment n := by
  have h (n : ℕ) : Continuous (fun u : ℝ => (quad17Coeff F n).re*u^n) := by fun_prop
  unfold quad17Poly
  rw [intervalIntegral.integral_finset_sum (f := fun n u => (quad17Coeff F n).re*u^n)
    (fun n _ => (h n).intervalIntegrable _ _)]
  exact Finset.sum_congr rfl fun n _ => by
    rw [intervalIntegral.integral_const_mul,integral_pow]; rfl

theorem quad17_sum_poly (F : ℂ → ℂ) :
    quad17Sum x w (quad17Poly F 128) =
      ∑ n ∈ Finset.range 128, (quad17Coeff F n).re*quad17Sum x w (fun u => u^n) := by
  simp only [quad17Sum,quad17Poly,Finset.mul_sum]
  rw [Finset.sum_comm]
  exact Finset.sum_congr rfl fun n _ => Finset.sum_congr rfl fun i _ => by ring

theorem quad17_poly_error (hq : Quad17Rule x w)
    (hb : ∀ z ∈ Metric.sphere (0:ℂ) 1, ‖F z‖ ≤ 10000) :
    |(∫ u in -(1/2)..1/2, quad17Poly F 128 u) - quad17Sum x w (quad17Poly F 128)| ≤
      128 * (10000 * (1/10^40)) := by
  rw [quad17_int_poly,quad17_sum_poly,←Finset.sum_sub_distrib]
  refine (Finset.abs_sum_le_sum_abs _ _).trans ?_
  refine (Finset.sum_le_sum (g := fun _ => 10000*(1/10^40)) (fun n hn => ?_)).trans_eq (by simp)
  rw [←mul_sub,abs_mul]
  exact mul_le_mul ((Complex.abs_re_le_abs _).trans (quad17_coeff hb n))
    (hq.test n (Finset.mem_range.mp hn)) (abs_nonneg _) (by norm_num)

end Selection
