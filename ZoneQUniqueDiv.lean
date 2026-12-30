import ZoneQUniqueRoots
import Mathlib.Algebra.GeomSum

/-! A divided difference of the Rodrigues polynomial and two explicit
finite sums, one for its diagonal and one for its integral. -/
noncomputable section
open Polynomial
namespace Selection

def zoneQPowerDiv (q : ℝ) (d : ℕ) : Polynomial ℝ :=
  ∑ i ∈ Finset.range d, X^i * (C q)^(d-1-i)

def zoneQRodDiv (n : ℕ) (q : ℝ) : Polynomial ℝ :=
  ∑ j ∈ Finset.range (n+1), C (zoneQRodCoeff n j) * zoneQPowerDiv q (2*j-n)

def zoneQPowerMean (q : ℝ) (d : ℕ) : ℝ :=
  ∑ i ∈ Finset.range d, ((1-(-1:ℝ)^(i+1))/((i:ℝ)+1)) * q^(d-1-i)

def zoneQRodMean (n : ℕ) (q : ℝ) : ℝ :=
  ∑ j ∈ Finset.range (n+1), zoneQRodCoeff n j * zoneQPowerMean q (2*j-n)

def zoneQRodDiag (n : ℕ) (q : ℝ) : ℝ :=
  ∑ j ∈ Finset.range (n+1), zoneQRodCoeff n j *
    (((2*j-n:ℕ):ℝ) * q^(2*j-n-1))

theorem zoneQPowerDiv_mul (q : ℝ) (d : ℕ) :
    zoneQPowerDiv q d * (X - C q) = X^d - (C q)^d :=
  geom_sum₂_mul X (C q) d

theorem zoneQRodDiv_mul (n : ℕ) (q : ℝ) :
    zoneQRodDiv n q * (X - C q) = zoneQRod n n - C (zoneQRodValue n q) := by
  rw [zoneQRodDiv,Finset.sum_mul,zoneQRod_polynomial,zoneQRodValue,map_sum,
    ← Finset.sum_sub_distrib]
  refine Finset.sum_congr rfl fun j _ => ?_
  rw [mul_assoc,zoneQPowerDiv_mul,mul_sub,map_mul,map_pow]

theorem zoneQPowerDiv_eval (q : ℝ) (d : ℕ) :
    (zoneQPowerDiv q d).eval q = (d:ℝ) * q^(d-1) := by
  simp only [zoneQPowerDiv,Polynomial.eval_finset_sum,Polynomial.eval_mul,
    Polynomial.eval_pow,Polynomial.eval_C,Polynomial.eval_X]
  calc
    _ = ∑ _i ∈ Finset.range d, q^(d-1) := by
      refine Finset.sum_congr rfl fun i hi => ?_
      have h := Finset.mem_range.mp hi
      rw [← pow_add,show i+(d-1-i)=d-1 by omega]
    _ = _ := by simp

theorem zoneQRodDiv_eval (n : ℕ) (q : ℝ) :
    (zoneQRodDiv n q).eval q = zoneQRodDiag n q := by
  simp only [zoneQRodDiv,zoneQRodDiag,Polynomial.eval_finset_sum,Polynomial.eval_mul,
    Polynomial.eval_C,zoneQPowerDiv_eval]

theorem zoneQPowerDiv_mean (q : ℝ) (d : ℕ) :
    (∫ t in (-1:ℝ)..1, (zoneQPowerDiv q d).eval t) = zoneQPowerMean q d := by
  have hi (i : ℕ) (_ : i ∈ Finset.range d) :
      IntervalIntegrable (fun t : ℝ => t^i * q^(d-1-i)) MeasureTheory.volume (-1) 1 :=
    ((continuous_id.pow i).mul continuous_const).intervalIntegrable _ _
  simp only [zoneQPowerDiv,zoneQPowerMean,Polynomial.eval_finset_sum,Polynomial.eval_mul,
    Polynomial.eval_pow,Polynomial.eval_C,Polynomial.eval_X]
  rw [intervalIntegral.integral_finset_sum hi]
  refine Finset.sum_congr rfl fun i _ => ?_
  rw [intervalIntegral.integral_mul_const,integral_pow,one_pow]

theorem zoneQRodDiv_mean (n : ℕ) (q : ℝ) :
    (∫ t in (-1:ℝ)..1, (zoneQRodDiv n q).eval t) = zoneQRodMean n q := by
  have hi (j : ℕ) (_ : j ∈ Finset.range (n+1)) :
      IntervalIntegrable (fun t => zoneQRodCoeff n j * (zoneQPowerDiv q (2*j-n)).eval t)
        MeasureTheory.volume (-1) 1 :=
    (continuous_const.mul (zoneQPowerDiv q (2*j-n)).continuous).intervalIntegrable _ _
  simp only [zoneQRodDiv,zoneQRodMean,Polynomial.eval_finset_sum,Polynomial.eval_mul,Polynomial.eval_C]
  rw [intervalIntegral.integral_finset_sum hi]
  refine Finset.sum_congr rfl fun j _ => ?_
  rw [intervalIntegral.integral_const_mul,zoneQPowerDiv_mean]

end Selection
