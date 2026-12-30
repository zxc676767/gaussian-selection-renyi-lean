import ZoneQUniqueRoots
import Mathlib.Data.Nat.Choose.Basic

/-! Exact integer tests for isolating the ordered nodes. Scaling by the
positive power of the common denominator avoids division in the sign
test. The binomial coefficient is evaluated by a falling factorial. -/
noncomputable section
open Set
namespace Selection

def zoneQAcc (f : ℕ → ℤ) : ℕ → ℤ
  | 0 => 0
  | k+1 => zoneQAcc f k + f k

theorem zoneQAcc_sum (f : ℕ → ℤ) (n : ℕ) :
    zoneQAcc f n = ∑ j ∈ Finset.range n, f j := by
  induction n with
  | zero => simp [zoneQAcc]
  | succ n ih => rw [zoneQAcc,ih,Finset.sum_range_succ]

def zoneQScaled (n : ℕ) (p : ℤ) (d : ℕ) : ℤ :=
  zoneQAcc (fun j => (-1:ℤ)^(n-j) *
    ((n.descFactorial j / j.factorial * (2*j).descFactorial n : ℕ):ℤ) *
    p^(2*j-n) * (d:ℤ)^(n-(2*j-n))) (n+1)

theorem zoneQ_scaled_powers {n k : ℕ} (hk : k ≤ n) {d : ℝ} (hd : d ≠ 0)
    (p : ℝ) : d^n * (p/d)^k = p^k * d^(n-k) := by
  rw [div_pow,← mul_div_assoc]
  apply (div_eq_iff (pow_ne_zero k hd)).mpr
  rw [mul_assoc,← pow_add,Nat.sub_add_cancel hk,mul_comm]

theorem zoneQScaled_real (n : ℕ) (p : ℤ) {d : ℕ} (hd : 0 < d) :
    (zoneQScaled n p d : ℝ) = (d:ℝ)^n * zoneQRodValue n ((p:ℝ) / d) := by
  have hd' : (d:ℝ) ≠ 0 := by positivity
  rw [zoneQScaled,zoneQAcc_sum,Int.cast_sum,zoneQRodValue,Finset.mul_sum]
  refine Finset.sum_congr rfl fun j hj => ?_
  have hj' := Finset.mem_range.mp hj
  rw [← Nat.choose_eq_descFactorial_div_factorial,zoneQRodCoeff,
    mul_left_comm ((d:ℝ)^n),zoneQ_scaled_powers (by omega) hd']
  push_cast
  ring

theorem zoneQ_scaled_sign (n : ℕ) (a b : ℤ) {d : ℕ} (hd : 0 < d)
    (hs : zoneQScaled n a d * zoneQScaled n b d ≤ 0) :
    zoneQRodValue n ((a:ℝ)/d) * zoneQRodValue n ((b:ℝ)/d) ≤ 0 := by
  have h : ((zoneQScaled n a d : ℝ) * (zoneQScaled n b d : ℝ)) ≤ 0 := by exact_mod_cast hs
  rw [zoneQScaled_real n a hd,zoneQScaled_real n b hd,mul_mul_mul_comm] at h
  apply le_of_mul_le_mul_left _ (show 0 < (d:ℝ)^n * (d:ℝ)^n by positivity)
  rwa [mul_zero]

theorem zoneQ_isolate_int {x : Fin 64 → ℝ} (hx : StrictMono x) (ho : ZoneRule x)
    {a b : Fin 64 → ℤ} {d : ℕ} (hd : 0 < d)
    (hab : ∀ i, a i ≤ b i) (hsep : ∀ i j, i < j → b i < a j)
    (hs : ∀ i, zoneQScaled 64 (a i) d * zoneQScaled 64 (b i) d ≤ 0) :
    ∀ i, x i ∈ Icc ((a i:ℝ)/d) ((b i:ℝ)/d) := by
  have hd' : (0:ℝ) < d := by exact_mod_cast hd
  apply zoneQ_isolate (a := fun i => (a i:ℝ)/d) (b := fun i => (b i:ℝ)/d) hx ho
  · exact fun i => div_le_div_of_nonneg_right (Int.cast_le.mpr (hab i)) hd'.le
  · exact fun i j h => div_lt_div_of_pos_right (Int.cast_lt.mpr (hsep i j h)) hd'
  exact fun i => zoneQ_scaled_sign _ _ _ hd (hs i)

end Selection
