import ZoneLift

/-! A real polynomial in the original panel coordinate. -/
noncomputable section
open Polynomial Real
namespace Selection

def ringT (U : ℝ[X]) : ℕ → ℝ[X]
  | 0 => 1
  | 1 => U
  | i+2 => C 2 * (U*ringT U (i+1)) - ringT U i

def ringSum (U : ℝ[X]) (n : ℕ) (a : ℕ → ℝ) : ℝ[X] :=
  ∑ i ∈ Finset.range (n+1), C (a i) * ringT U i

theorem ringT_degree {U : ℝ[X]} (h : U.natDegree ≤ 1) (i : ℕ) :
    (ringT U i).natDegree ≤ i := by
  induction i using Nat.twoStepInduction with
  | zero => simp [ringT]
  | one => exact h
  | more i hi hj =>
    rw [ringT]
    refine (natDegree_sub_le _ _).trans (max_le ?_ (by omega))
    exact (natDegree_C_mul_le _ _).trans ((natDegree_mul_le_of_le h hj).trans (by omega))

theorem ringSum_degree {U : ℝ[X]} (h : U.natDegree ≤ 1) (n : ℕ) (a : ℕ → ℝ) :
    (ringSum U n a).natDegree ≤ n := by
  unfold ringSum
  apply natDegree_sum_le_of_forall_le
  intro i hi
  exact (natDegree_C_mul_le _ _).trans
    ((ringT_degree h i).trans (Nat.le_of_lt_succ (Finset.mem_range.mp hi)))

theorem ringT_eval {U : ℝ[X]} {x t : ℝ} (h : U.eval x = cos t) (i : ℕ) :
    (ringT U i).eval x = cos ((i:ℝ)*t) := by
  induction i using Nat.twoStepInduction with
  | zero => simp [ringT]
  | one => simpa [ringT] using h
  | more i hi hj =>
    rw [ringT,eval_sub,eval_mul,eval_C,eval_mul,h,hj,hi,zone_cos_step,mul_assoc]

theorem ringSum_eval {U : ℝ[X]} {x t : ℝ} (h : U.eval x = cos t)
    (n : ℕ) (a : ℕ → ℝ) :
    (ringSum U n a).eval x = zoneCosFit (n+1) a t := by
  rw [ringSum,eval_finset_sum,zoneCosFit]
  exact Finset.sum_congr rfl fun i _ => by rw [eval_mul,eval_C,ringT_eval h]

end Selection
