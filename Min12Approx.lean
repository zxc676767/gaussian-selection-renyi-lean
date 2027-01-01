import Min12Coeff

noncomputable section
open Set Real MeasureTheory Filter ProbabilityTheory
open scoped Topology
namespace Selection

open Finset

def min12Approx (N : ℕ) (A c u : ℝ) :=
  ∑ j ∈ range N, (min12Even A j+u*min12Odd A c j)*(u^2)^j

def min12Integral (N : ℕ) (A c : ℝ) :=
  ∑ j ∈ range N, (min12Even A j/(2*(j:ℝ)+1)+min12Odd A c j/(2*(j:ℝ)+2))

theorem min12_average (N : ℕ) (A c u : ℝ) :
    (∫ v in (0:ℝ)..1, tri8Trunc N (min12Theta A c v*u^2)) =
      ∑ j ∈ range N, min12Moment A c j*(u^2)^j/(j.factorial:ℝ) := by
  have hh (j : ℕ) : Continuous (fun v => (min12Theta A c v*u^2)^j/(j.factorial:ℝ)) := by
    unfold min12Theta
    fun_prop
  unfold tri8Trunc
  refine Eq.trans (intervalIntegral.integral_finset_sum (μ := volume) (s := range N)
    (a := 0) (b := 1) (f := fun j v => (min12Theta A c v*u^2)^j/(j.factorial:ℝ))
    (fun j _ => (hh j).intervalIntegrable 0 1)) ?_
  refine sum_congr rfl ?_
  intro j _
  simp only [mul_pow,intervalIntegral.integral_div,intervalIntegral.integral_mul_const,
    min12Moment]

theorem min12_approx_formula (N : ℕ) (A c u : ℝ) :
    min12Approx N A c u = (1/2)*tri8Trunc N (A*u^2)+c*scoreNormalConst*u*
      (∫ v in (0:ℝ)..1, tri8Trunc N (min12Theta A c v*u^2)) := by
  rw [min12_average,min12Approx,tri8Trunc,mul_sum,mul_sum,←sum_add_distrib]
  refine sum_congr rfl ?_
  intro j _
  rw [min12Odd,min12Even,mul_pow A]
  ring

theorem min12_approx_cont (N : ℕ) (A c : ℝ) : Continuous (min12Approx N A c) := by
  unfold min12Approx
  fun_prop

theorem min12_integrate_pair (E O : ℝ) (j : ℕ) :
    (∫ u in (0:ℝ)..1, (E+u*O)*(u^2)^j) =
      E/(2*(j:ℝ)+1) + O/(2*(j:ℝ)+2) := by
  have he (u : ℝ) : (E+u*O)*(u^2)^j = E*u^(2*j)+O*u^(2*j+1) := by
    rw [pow_succ u (2*j),←pow_mul]
    ring
  have hc (k : ℕ) (v : ℝ) : Continuous (fun u : ℝ => v*u^k) := by fun_prop
  simp only [he]
  rw [intervalIntegral.integral_add ((hc _ _).intervalIntegrable 0 1)
    ((hc _ _).intervalIntegrable 0 1)]
  simp only [intervalIntegral.integral_const_mul,integral_pow,one_pow,
    zero_pow (Nat.succ_ne_zero _),sub_zero]
  push_cast
  ring

theorem min12_approx_integral (N : ℕ) (A c : ℝ) :
    (∫ u in (0:ℝ)..1, min12Approx N A c u) = min12Integral N A c := by
  have hc (j : ℕ) : Continuous (fun u : ℝ => (min12Even A j+u*min12Odd A c j)*(u^2)^j) := by
    fun_prop
  unfold min12Approx min12Integral
  refine Eq.trans (intervalIntegral.integral_finset_sum (μ := volume) (s := range N)
    (a := 0) (b := 1) (f := fun j u => (min12Even A j+u*min12Odd A c j)*(u^2)^j)
    (fun j _ => (hc j).intervalIntegrable 0 1)) ?_
  exact sum_congr rfl fun j _ => min12_integrate_pair _ _ j

end Selection
