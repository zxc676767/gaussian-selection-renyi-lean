import ZoneQRolle
import Mathlib.LinearAlgebra.Lagrange
import Mathlib.MeasureTheory.Integral.FundThmCalculus

/-! Orthogonality follows by transferring each derivative to the test
polynomial in turn. A polynomial determination lemma identifies the
Rodrigues polynomial up to its nonzero leading coefficient. -/
noncomputable section
open Polynomial Set
namespace Selection

theorem zoneQRod_orth {n k : ℕ} (hk : k ≤ n) {Q : Polynomial ℝ}
    (hQ : derivative^[k] Q = 0) :
    (∫ t in (-1:ℝ)..1, Q.eval t * (zoneQRod n k).eval t) = 0 := by
  induction k generalizing Q with
  | zero =>
    rw [Function.iterate_zero_apply] at hQ
    simp [hQ]
  | succ k ih =>
    rw [Function.iterate_succ_apply] at hQ
    obtain ⟨ha,hb⟩ := zoneQRod_end hk
    have hz := ih (by omega) hQ
    rw [zoneQRod_succ,intervalIntegral.integral_mul_deriv_eq_deriv_mul
      (fun t _ => Q.hasDerivAt t) (fun t _ => (zoneQRod n k).hasDerivAt t)
      (Q.derivative.differentiable.continuous.intervalIntegrable _ _)
      ((zoneQRod n k).derivative.differentiable.continuous.intervalIntegrable _ _)]
    rw [ha,hb,hz]
    ring

theorem zoneQRod_top {n : ℕ} (hn : 0 < n) : (zoneQRod n n).leadingCoeff ≠ 0 := by
  apply leadingCoeff_ne_zero.mpr
  intro h
  have hd := zoneQRod_degree (le_refl n)
  rw [h,natDegree_zero] at hd
  omega

theorem zoneQRod_nodal {n : ℕ} (hn : 0 < n) {x : Fin n → ℝ} (hx : StrictMono x)
    (he : ∀ i, (zoneQRod n n).eval (x i) = 0) :
    zoneQRod n n = C (zoneQRod n n).leadingCoeff * Lagrange.nodal Finset.univ x := by
  have hc := zoneQRod_top hn
  have hd : (zoneQRod n n).degree = ↑((Finset.univ : Finset (Fin n)).card) := by
    rw [degree_eq_natDegree (leadingCoeff_ne_zero.mp hc),zoneQRod_degree (le_refl n)]
    simp only [Finset.card_univ,Fintype.card_fin]
    have he' : 2*n-n = n := by omega
    rw [he']
  apply Polynomial.eq_of_degree_le_of_eval_index_eq Finset.univ hx.injective.injOn hd.le
  · rw [degree_C_mul hc,Lagrange.degree_nodal,hd]
  · rw [leadingCoeff_mul,leadingCoeff_C,Lagrange.nodal_monic.leadingCoeff,mul_one]
  · intro i hi
    rw [he,Polynomial.eval_mul,Lagrange.eval_nodal_at_node hi,mul_zero]

theorem zoneQRod_nodal_orth {n : ℕ} (hn : 0 < n) {x : Fin n → ℝ} (hx : StrictMono x)
    (he : ∀ i, (zoneQRod n n).eval (x i) = 0) {k : ℕ} (hk : k < n) :
    (∫ t in (-1:ℝ)..1, (Lagrange.nodal Finset.univ x).eval t * t^k) = 0 := by
  have hQ : derivative^[n] ((X : Polynomial ℝ)^k) = 0 :=
    iterate_derivative_eq_zero (by simpa using hk)
  have h := zoneQRod_orth (le_refl n) hQ
  have heq (t : ℝ) : ((X : Polynomial ℝ)^k).eval t * (zoneQRod n n).eval t =
      (zoneQRod n n).leadingCoeff * ((Lagrange.nodal Finset.univ x).eval t * t^k) := by
    conv_lhs => rw [zoneQRod_nodal hn hx he]
    rw [Polynomial.eval_mul,Polynomial.eval_pow,Polynomial.eval_X,Polynomial.eval_C]
    ring
  simp_rw [heq] at h
  rw [intervalIntegral.integral_const_mul] at h
  exact (mul_eq_zero.mp h).resolve_left (zoneQRod_top hn)

end Selection
