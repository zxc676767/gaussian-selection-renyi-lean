import Mathlib.Analysis.SpecialFunctions.Integrals
import Mathlib.Tactic.FunProp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-! Polynomial enclosures tailored to the unit-interval representation.
The truncation parameter is free. -/
noncomputable section
open Real Finset Set MeasureTheory
namespace Selection

def tri8Trunc (N : ℕ) (x : ℝ) := ∑ m ∈ range N, x^m/m.factorial
def tri8Err (N : ℕ) (r : ℝ) := r^N/N.factorial*2
def tri8Poly (N : ℕ) (x : ℝ) := ∑ m ∈ range N, (x^m/m.factorial)/((2*m:ℕ)+1:ℝ)

theorem tri8_exp_trunc {N : ℕ} {r x : ℝ} (hn : 2*r ≤ (N:ℝ)+1) (hx : |x| ≤ r) :
    |exp x-tri8Trunc N x| ≤ tri8Err N r := by
  have hh : Complex.abs (x:ℂ) / (N.succ:ℝ) ≤ 1/2 := by
    rw [Complex.abs_ofReal,Nat.cast_succ,div_le_iff₀ (by positivity)]
    linarith
  have h := Complex.exp_bound' (x := x) (n := N) hh
  have hu : |exp x-tri8Trunc N x| ≤ |x|^N/N.factorial*2 := by
    unfold tri8Trunc
    convert h using 2 <;>
      simp only [← Complex.abs_ofReal, ← Complex.ofReal_sub, ← Complex.ofReal_exp,
        ← Complex.ofReal_sum, ← Complex.ofReal_pow, ← Complex.ofReal_div, ← Complex.ofReal_natCast]
  exact hu.trans (mul_le_mul_of_nonneg_right
    (div_le_div_of_nonneg_right (pow_le_pow_left₀ (abs_nonneg x) hx N)
      (Nat.cast_nonneg _)) (by norm_num))

set_option maxHeartbeats 600000 in
theorem tri8_integral_trunc (N : ℕ) (x : ℝ) :
    (∫ t in (0:ℝ)..1, tri8Trunc N (x*t^2)) = tri8Poly N x := by
  have hh (m : ℕ) : Continuous (fun t : ℝ => (x*t^2)^m/m.factorial) := by fun_prop
  unfold tri8Trunc tri8Poly
  refine Eq.trans (intervalIntegral.integral_finset_sum (μ := volume) (s := range N)
    (a := 0) (b := 1) (f := fun (m : ℕ) (t : ℝ) => (x*t^2)^m/m.factorial)
    (fun m _ => (hh m).intervalIntegrable 0 1)) ?_
  refine sum_congr rfl ?_
  intro m _
  simp only [mul_pow,← pow_mul,intervalIntegral.integral_div,intervalIntegral.integral_const_mul,
    integral_pow,one_pow,zero_pow (Nat.succ_ne_zero _),sub_zero]
  ring

theorem tri8_integral_error {f g : ℝ → ℝ} {r : ℝ}
    (hf : Continuous f) (hg : Continuous g) (h : ∀ t ∈ Icc (0:ℝ) 1, |f t-g t| ≤ r) :
    |(∫ t in (0:ℝ)..1, f t) - ∫ t in (0:ℝ)..1, g t| ≤ r := by
  rw [← intervalIntegral.integral_sub (hf.intervalIntegrable 0 1) (hg.intervalIntegrable 0 1)]
  have ht := intervalIntegral.norm_integral_le_of_norm_le_const
    (a := 0) (b := 1) (C := r) (f := fun t => f t - g t) (fun t ht => by
      rw [uIoc_of_le zero_le_one] at ht
      exact (norm_eq_abs _).trans_le (h t (Ioc_subset_Icc_self ht)))
  simpa only [norm_eq_abs,sub_zero,abs_one,mul_one] using ht

theorem tri8_exp_scale {r x t : ℝ} (hx : |x| ≤ r) (ht : t ∈ Icc (0:ℝ) 1) :
    |x*t^2| ≤ r := by
  rw [abs_mul,abs_of_nonneg (sq_nonneg t)]
  exact (mul_le_of_le_one_right (abs_nonneg _) (pow_le_one₀ ht.1 ht.2)).trans hx

theorem tri8_poly_error {N : ℕ} {r x : ℝ} (hn : 2*r ≤ (N:ℝ)+1) (hx : |x| ≤ r) :
    |(∫ t in (0:ℝ)..1, exp (x*t^2))-tri8Poly N x| ≤ tri8Err N r := by
  rw [← tri8_integral_trunc]
  apply tri8_integral_error (by fun_prop) (by unfold tri8Trunc; fun_prop)
  exact fun t ht => tri8_exp_trunc hn (tri8_exp_scale hx ht)

end Selection

