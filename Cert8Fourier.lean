import Mathlib.RingTheory.RootsOfUnity.Complex
import Mathlib.Algebra.Polynomial.Eval.Degree
import Mathlib.Analysis.Normed.Group.Basic
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Linarith

/-! Cauchy's coefficient bound via a finite root-of-unity sum. -/
noncomputable section
open Polynomial Finset
namespace Selection

theorem cert8_orth {N k i : ℕ} {ζ : ℂ}
    (hζ : IsPrimitiveRoot ζ N) (hi : i < N) (hk : k < N) :
    (∑ j ∈ range N, (ζ^i / ζ^k)^j) = if i=k then (N:ℂ) else 0 := by
  have hN := (Nat.zero_le k).trans_lt hk
  have hz := hζ.ne_zero hN.ne'
  split
  next h => simp [h,div_self (pow_ne_zero _ hz)]
  next h =>
    have hne : ζ^i/ζ^k ≠ 1 := fun e => h (hζ.pow_inj hi hk ((div_eq_one_iff_eq
      (pow_ne_zero _ hz)).mp e))
    apply mul_right_cancel₀ (sub_ne_zero.mpr hne)
    rw [geom_sum_mul,div_pow,← pow_mul,← pow_mul,mul_comm i,mul_comm k,pow_mul,pow_mul,
      hζ.pow_eq_one,one_pow,one_pow,div_one,sub_self,zero_mul]

theorem cert8_cauchy {N k : ℕ} {P : ℝ[X]} {r C : ℝ}
    (hP : P.natDegree < N) (hk : k < N) (hr : 0 < r)
    (hc : ∀ z : ℂ, ‖z‖ = r → ‖P.eval₂ Complex.ofRealHom z‖ ≤ C) :
    |P.coeff k| * r^k ≤ C := by
  have hN := (Nat.zero_le k).trans_lt hk
  let ζ := Complex.exp (2 * Real.pi * Complex.I / N)
  have hz : IsPrimitiveRoot ζ N := Complex.isPrimitiveRoot_exp N hN.ne'
  have hn : ‖ζ‖ = 1 := by
    have h : ‖ζ‖ ^ N = 1 := by rw [← norm_pow,hz.pow_eq_one,norm_one]
    exact (pow_left_inj₀ (norm_nonneg _) zero_le_one hN.ne').mp (by rwa [one_pow])
  let v (j : ℕ) := P.eval₂ Complex.ofRealHom ((r:ℂ)*ζ^j) / (ζ^k)^j
  have he : (∑ j ∈ range N, v j) = Complex.ofRealHom (P.coeff k)*(r:ℂ)^k*N := by
    simp only [v,eval₂_eq_sum_range' _ hP,Finset.sum_div]
    rw [sum_comm]
    have h (i : ℕ) (hi : i ∈ range N) :
        (∑ j ∈ range N, Complex.ofRealHom (P.coeff i) * ((r:ℂ)*ζ^j)^i / (ζ^k)^j) =
        Complex.ofRealHom (P.coeff i)*(r:ℂ)^i * (if i=k then (N:ℂ) else 0) := by
      rw [← cert8_orth hz (mem_range.mp hi) hk,mul_sum]
      refine sum_congr rfl fun j _ => ?_
      rw [mul_pow,div_pow,← pow_mul,mul_comm j,pow_mul]
      ring
    rw [sum_congr rfl h]
    simp [mul_ite,hk]
  have hm : ‖∑ j ∈ range N, v j‖ ≤ N*C := by
    apply (norm_sum_le _ _).trans
    have h (j : ℕ) (_ : j ∈ range N) : ‖v j‖ ≤ C := by
      unfold v
      rw [norm_div,norm_pow,norm_pow,hn,one_pow,one_pow,div_one]
      apply hc
      rw [norm_mul,Complex.norm_real,Real.norm_eq_abs,abs_of_pos hr,norm_pow,hn,one_pow,mul_one]
    exact (sum_le_sum h).trans_eq (by simp)
  rw [he,norm_mul,norm_mul,norm_pow,Complex.norm_real,Real.norm_eq_abs,
    abs_of_pos hr,Complex.norm_natCast] at hm
  apply le_of_mul_le_mul_right _ (Nat.cast_pos.mpr hN : 0 < (N:ℝ))
  rw [mul_comm C]
  simpa using hm

end Selection
