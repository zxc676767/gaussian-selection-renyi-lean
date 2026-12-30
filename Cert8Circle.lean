import Cert8Gauss
import Cert8Pair
import Cert8Fourier
import Cert8Radius

/-! Stability of every normalised Bernstein coefficient by a finite
Cauchy estimate and a binomial mode estimate. -/
noncomputable section
open Polynomial Finset
namespace Selection

theorem cert8_circle (z : ℂ) {i M : ℕ} (hi : i ≤ 384) (hm : 8192 ≤ M) :
    ‖(1+z)^(M-i)*(zoneV i).eval₂ Complex.ofRealHom z‖ ≤ 10^5 * (1+‖z‖)^M := by
  obtain ⟨A,B,hs,hp,h⟩ := cert8_pair z
  have ht : ‖1+z‖^2 = ‖A‖*‖B‖ := by rw [← norm_mul,hp,norm_pow]
  have hd : 7808 ≤ M-i := by omega
  have hr : 0 < 1+‖z‖ := by positivity
  have ha := cert8_growth hi hd (norm_nonneg A) hr ht h
  rw [mul_comm] at ht
  rw [add_comm] at h
  have hb := cert8_growth hi hd (norm_nonneg B) hr ht h
  rw [Nat.sub_add_cancel (show i ≤ M by omega)] at ha hb
  have h1 := norm_add_le (A^i) (B^i)
  rw [← cert8_pair_eval hs hp,norm_mul,norm_pow,norm_pow,show ‖(2:ℂ)‖ = 2 by simp] at h1
  rw [norm_mul,norm_pow]
  have h2 := mul_le_mul_of_nonneg_left h1 (pow_nonneg (norm_nonneg (1+z)) (M-i))
  linarith only [h2,ha,hb]

theorem cert8_series {a : ℕ → ℝ} {M N : ℕ} {E : ℝ}
    (h : ∀ j < N, |a j| ≤ E) (he : 0 ≤ E) (hn : N ≤ 384) (hm : 8192 ≤ M)
    (z : ℂ) :
    ‖(zoneLift M N a).eval₂ Complex.ofRealHom z‖ ≤ N * (E * (10^5 * (1+‖z‖)^M)) := by
  rw [zoneLift,eval₂_finset_sum]
  apply (norm_sum_le _ _).trans
  calc
    _ ≤ ∑ _j ∈ range N, E * (10^5 * (1+‖z‖)^M) := by
      refine sum_le_sum fun j hj => ?_
      have hj' := mem_range.mp hj
      rw [eval₂_mul,eval₂_C,eval₂_mul,eval₂_pow,eval₂_add,eval₂_one,eval₂_X,norm_mul]
      change ‖((a j):ℂ)‖ * _ ≤ _
      rw [Complex.norm_real,Real.norm_eq_abs]
      exact mul_le_mul (h j hj') (cert8_circle z (by omega) hm) (norm_nonneg _) he
    _ = _ := by simp

theorem cert8_stability {a : ℕ → ℝ} {M N k : ℕ} {E : ℝ}
    (h : ∀ j < N, |a j| ≤ E) (he : 0 ≤ E) (hn : N ≤ 384) (hm : 8192 ≤ M)
    (hk : k ≤ M) :
    |(zoneLift M N a).coeff k| ≤ N*E*10^5*(M+1)*(M.choose k:ℝ) := by
  obtain ⟨r,hr,hb⟩ := cert8_radius hk
  have hdeg := zoneLift_degree (show N ≤ M+1 by omega) a
  apply le_of_mul_le_mul_right _ (pow_pos hr k)
  apply le_trans (cert8_cauchy (Nat.lt_succ_of_le hdeg) (Nat.lt_succ_of_le hk) hr
    (C := N * (E * (10^5 * (1+r)^M))) ?_)
  · apply le_trans (mul_le_mul_of_nonneg_left
      (mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left hb (by norm_num : (0:ℝ) ≤ 10^5)) he)
      (Nat.cast_nonneg N))
    exact le_of_eq (by ring)
  intro z hz
  rw [← hz]
  exact cert8_series h he hn hm _

end Selection
