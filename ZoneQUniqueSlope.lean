import ZoneQUniqueInt
import ZoneQUniqueWeight

/-! In even degree every nonconstant monomial has an odd derivative
power. Each term of the derivative is therefore monotone on the full
real line, with direction set by its coefficient. -/
noncomputable section
open Set
namespace Selection

def zoneQSlopeTerm (j : ℕ) (p : ℤ) (d : ℕ) : ℤ :=
  (-1:ℤ)^(64-j) *
    (((64:ℕ).descFactorial j / j.factorial * (2*j).descFactorial 64 * (2*j-64) : ℕ):ℤ) *
    p^(2*j-64-1) * (d:ℤ)^(64-(2*j-64-1))

def zoneQSlopeLo (a b : ℤ) (d : ℕ) : ℤ :=
  zoneQAcc (fun j => min (zoneQSlopeTerm j a d) (zoneQSlopeTerm j b d)) 65

def zoneQSlopeHi (a b : ℤ) (d : ℕ) : ℤ :=
  zoneQAcc (fun j => max (zoneQSlopeTerm j a d) (zoneQSlopeTerm j b d)) 65

def zoneQSlopeReal (j : ℕ) (t : ℝ) : ℝ :=
  ((2*j-64:ℕ):ℝ) * t^(2*j-64-1)

theorem zoneQSlope_mono (j : ℕ) : Monotone (zoneQSlopeReal j) := by
  intro x y hxy
  unfold zoneQSlopeReal
  by_cases h : 2*j ≤ 64
  · simp [Nat.sub_eq_zero_of_le h]
  have ho : Odd (2*j-64-1) := ⟨j-33,by omega⟩
  exact mul_le_mul_of_nonneg_left (ho.strictMono_pow.monotone hxy) (Nat.cast_nonneg _)

theorem zoneQSlope_cast {j : ℕ} (hj : j < 65) (p : ℤ) {d : ℕ} (hd : 0 < d) :
    (zoneQSlopeTerm j p d : ℝ) =
      ((d:ℝ)^64 * zoneQRodCoeff 64 j) * zoneQSlopeReal j ((p:ℝ)/d) := by
  have hd' : (d:ℝ) ≠ 0 := by positivity
  have he := zoneQ_scaled_powers (n := 64) (k := 2*j-64-1) (by omega) hd' (p:ℝ)
  rw [zoneQSlopeTerm,← Nat.choose_eq_descFactorial_div_factorial,zoneQSlopeReal,
    zoneQRodCoeff]
  push_cast
  calc
    _ = ((-1:ℝ)^(64-j) * (↑((64:ℕ).choose j):ℝ) * (2*j).descFactorial 64 *
      ((2*j-64:ℕ):ℝ)) * ((p:ℝ)^(2*j-64-1) * (d:ℝ)^(64-(2*j-64-1))) := by ring
    _ = _ := by rw [← he];ring

theorem zoneQSlope_single {j : ℕ} (hj : j < 65) {t : ℝ} {a b : ℤ} {d : ℕ} (hd : 0 < d)
    (ht : t ∈ Icc ((a:ℝ)/d) ((b:ℝ)/d)) :
    ((d:ℝ)^64 * zoneQRodCoeff 64 j) * zoneQSlopeReal j t ∈
      Icc ((min (zoneQSlopeTerm j a d) (zoneQSlopeTerm j b d):ℤ):ℝ)
          ((max (zoneQSlopeTerm j a d) (zoneQSlopeTerm j b d):ℤ):ℝ) := by
  rw [Int.cast_min,Int.cast_max,zoneQSlope_cast hj a hd,zoneQSlope_cast hj b hd]
  rcases le_total 0 ((d:ℝ)^64 * zoneQRodCoeff 64 j) with h|h
  · exact ⟨(min_le_left _ _).trans (mul_le_mul_of_nonneg_left (zoneQSlope_mono j ht.1) h),
      (mul_le_mul_of_nonneg_left (zoneQSlope_mono j ht.2) h).trans (le_max_right _ _)⟩
  exact ⟨(min_le_right _ _).trans (mul_le_mul_of_nonpos_left (zoneQSlope_mono j ht.2) h),
    (mul_le_mul_of_nonpos_left (zoneQSlope_mono j ht.1) h).trans (le_max_left _ _)⟩

theorem zoneQSlope_bound {t : ℝ} {a b : ℤ} {d : ℕ} (hd : 0 < d)
    (ht : t ∈ Icc ((a:ℝ)/d) ((b:ℝ)/d)) :
    (d:ℝ)^64 * zoneQRodDiag 64 t ∈
      Icc (zoneQSlopeLo a b d : ℝ) (zoneQSlopeHi a b d : ℝ) := by
  rw [zoneQSlopeLo,zoneQSlopeHi,zoneQAcc_sum,zoneQAcc_sum,Int.cast_sum,Int.cast_sum,
    zoneQRodDiag,Finset.mul_sum]
  simp_rw [← mul_assoc ((d:ℝ)^64)]
  constructor
  · exact Finset.sum_le_sum fun j hj => (zoneQSlope_single (Finset.mem_range.mp hj) hd ht).1
  exact Finset.sum_le_sum fun j hj => (zoneQSlope_single (Finset.mem_range.mp hj) hd ht).2

end Selection
