import Mathlib.Algebra.Polynomial.Eval.Degree
import Mathlib.Algebra.Polynomial.BigOperators
import ZoneCert

/-! Homogeneous Chebyshev recurrence and the degree-elevated interpolant. -/
noncomputable section
open Polynomial Real
namespace Selection

def zoneV : ℕ → ℝ[X]
  | 0 => 1
  | 1 => X - 1
  | i+2 => C 2 * ((X-1)*zoneV (i+1)) - (1+X)^2*zoneV i

def zoneLift (M N : ℕ) (a : ℕ → ℝ) : ℝ[X] :=
  ∑ i ∈ Finset.range N, C (a i) * ((1+X)^(M-i) * zoneV i)

theorem zone_base_degree : natDegree (1+X : ℝ[X]) ≤ 1 := by
  rw [add_comm,← map_one (C : ℝ →+* ℝ[X]),natDegree_X_add_C]

theorem zone_first_degree : natDegree (X-1 : ℝ[X]) ≤ 1 := by
  simpa only [map_one] using natDegree_X_sub_C_le (1:ℝ)

theorem zone_pow_degree (m : ℕ) : natDegree ((1+X : ℝ[X])^m) ≤ m :=
  (natDegree_pow_le_of_le m zone_base_degree).trans (by simp)

theorem zoneV_degree (n : ℕ) : (zoneV n).natDegree ≤ n := by
  induction n using Nat.twoStepInduction with
  | zero => simp [zoneV]
  | one => exact zone_first_degree
  | more i hi hj =>
    rw [zoneV]
    refine (natDegree_sub_le _ _).trans (max_le ?_ ?_)
    · exact (natDegree_C_mul_le _ _).trans
        ((natDegree_mul_le_of_le zone_first_degree hj).trans (by omega))
    · exact (natDegree_mul_le_of_le (zone_pow_degree 2) hi).trans (by omega)

theorem zoneLift_degree {M N : ℕ} (h : N ≤ M+1) (a : ℕ → ℝ) :
    (zoneLift M N a).natDegree ≤ M := by
  unfold zoneLift
  apply natDegree_sum_le_of_forall_le
  intro i hi
  have := Finset.mem_range.mp hi
  exact (natDegree_C_mul_le _ _).trans
    ((natDegree_mul_le_of_le (zone_pow_degree _) (zoneV_degree i)).trans (by omega))

theorem zone_cos_step (i : ℕ) (t : ℝ) :
    cos (((i+2:ℕ):ℝ)*t) = 2 * cos t * cos (((i+1:ℕ):ℝ)*t) - cos ((i:ℝ)*t) := by
  apply eq_sub_iff_add_eq.mpr
  rw [cos_add_cos,mul_assoc,mul_assoc (2:ℝ),mul_comm (cos t)]
  push_cast
  rw [show ((i+2:ℝ)*t + i*t)/2 = (i+1:ℝ)*t by ring,
    show ((i+2:ℝ)*t - i*t)/2 = t by ring]

theorem zoneV_eval {u t : ℝ} (h : u-1 = (1+u)*cos t) (n : ℕ) :
    (zoneV n).eval u = (1+u)^n * cos ((n:ℝ)*t) := by
  induction n using Nat.twoStepInduction with
  | zero => simp [zoneV]
  | one => simpa [zoneV] using h
  | more i hi hj =>
    rw [zoneV]
    simp only [eval_sub,eval_mul,eval_C,eval_add,eval_pow,eval_X,eval_one,h,hi,hj,
      zone_cos_step]
    ring

theorem zoneLift_eval {u t : ℝ} {M N : ℕ} (h : u-1 = (1+u)*cos t) (hd : N ≤ M+1)
    (a : ℕ → ℝ) : (zoneLift M N a).eval u = (1+u)^M * zoneCosFit N a t := by
  rw [zoneLift,eval_finset_sum,zoneCosFit,Finset.mul_sum]
  refine Finset.sum_congr rfl ?_
  intro i hi
  have hm : i ≤ M := by have := Finset.mem_range.mp hi; omega
  rw [eval_mul,eval_mul,eval_C,eval_pow,eval_add,eval_one,eval_X,zoneV_eval h,
    ← mul_assoc ((1+u)^(M-i)),← pow_add,Nat.sub_add_cancel hm]
  ring

end Selection
