import ZoneQPower
import Mathlib.Algebra.Polynomial.Div

/-! Degree 127 follows from the 64 low-order power identities and
the roots of one monic orthogonal polynomial. The orthogonality
of the polynomial is a finite identity involving only coefficients. -/
noncomputable section
open Polynomial MeasureTheory Set
namespace Selection

def ZoneQOrthogonal (a b : ℝ) (P : Polynomial ℝ) : Prop :=
  ∀ k < 64, (∑ i ∈ Finset.range 65, P.coeff i *
    ((b^(i+k+1)-a^(i+k+1))/(((i+k:ℕ):ℝ)+1))) = 0

variable {a b : ℝ} {w x : Fin 64 → ℝ} {P : Polynomial ℝ}

theorem zoneQ_orth_power (hab : a < b) (hd : P.natDegree = 64)
    (ho : ZoneQOrthogonal a b P) {k : ℕ} (hk : k < 64) :
    (∫ t in Ioc a b, P.eval t * t^k) = 0 := by
  have hi (i : ℕ) (_ : i ∈ Finset.range 65) :
      IntegrableOn (fun t : ℝ => P.coeff i * t^i * t^k) (Ioc a b) :=
    (((continuous_const.mul (continuous_id.pow i)).mul
      (continuous_id.pow k)).intervalIntegrable a b).1
  have hl : P.natDegree < 65 := by omega
  simp_rw [Polynomial.eval_eq_sum_range' hl,Finset.sum_mul]
  rw [integral_finset_sum _ hi,← ho k hk]
  refine Finset.sum_congr rfl fun i _ => ?_
  simp_rw [mul_assoc,← pow_add]
  rw [integral_mul_left,← intervalIntegral.integral_of_le hab.le,integral_pow]

theorem zoneQ_orth_eval (hab : a < b) (hd : P.natDegree = 64)
    (ho : ZoneQOrthogonal a b P) {Q : Polynomial ℝ} (hq : Q.natDegree < 64) :
    (∫ t in Ioc a b, P.eval t * Q.eval t) = 0 := by
  have hi (k : ℕ) (_ : k ∈ Finset.range 64) :
      IntegrableOn (fun t : ℝ => P.eval t * (Q.coeff k * t^k)) (Ioc a b) :=
    ((P.continuous.mul (continuous_const.mul (continuous_id.pow k))).intervalIntegrable a b).1
  simp_rw [Polynomial.eval_eq_sum_range' hq,Finset.mul_sum]
  rw [integral_finset_sum _ hi]
  refine Finset.sum_eq_zero fun k hk => ?_
  simp_rw [mul_left_comm _ (Q.coeff k)]
  rw [integral_mul_left,zoneQ_orth_power hab hd ho (Finset.mem_range.mp hk),mul_zero]

theorem zoneQ_orth_exact (hab : a < b) (hm : P.Monic) (hd : P.natDegree = 64)
    (ho : ZoneQOrthogonal a b P) (hr : ∀ j, P.eval (x j) = 0)
    (hw : ZoneQPowers a b w x 64) : ZoneQExact a b w x 128 := by
  intro T hT
  have hn : P ≠ 1 := by intro h;rw [h,natDegree_one] at hd;omega
  let R := T %ₘ P
  let Q := T /ₘ P
  have hR : R.natDegree < 64 := by
    rw [← hd]
    exact natDegree_modByMonic_lt T hm hn
  have hQ : Q.natDegree < 64 := by
    unfold Q
    rw [natDegree_divByMonic T hm,hd]
    omega
  have he (t : ℝ) : T.eval t = R.eval t + P.eval t * Q.eval t := by
    rw [← eval_mul,← eval_add]
    exact congrArg (Polynomial.eval t) (modByMonic_add_div T hm).symm
  have hi : IntegrableOn (fun t => R.eval t) (Ioc a b) :=
    (R.continuous.intervalIntegrable a b).1
  have hj : IntegrableOn (fun t => P.eval t * Q.eval t) (Ioc a b) :=
    ((P.continuous.mul Q.continuous).intervalIntegrable a b).1
  simp only [he,hr,zero_mul,add_zero]
  rw [integral_add hi hj,zoneQ_orth_eval hab hd ho hQ,add_zero]
  exact zoneQ_exact hab hw R hR

theorem zoneQ_orth_powers (hab : a < b) (hm : P.Monic) (hd : P.natDegree = 64)
    (ho : ZoneQOrthogonal a b P) (hr : ∀ j, P.eval (x j) = 0)
    (hw : ZoneQPowers a b w x 64) : ZoneQPowers a b w x 128 := by
  intro k hk
  have he := zoneQ_orth_exact hab hm hd ho hr hw (X^k) (by simpa using hk)
  simp only [eval_pow,eval_X] at he
  rwa [← intervalIntegral.integral_of_le hab.le,integral_pow] at he

theorem zoneQ_base_orth (hm : P.Monic) (hd : P.natDegree = 64)
    (ho : ZoneQOrthogonal (-1) 1 P) (hr : ∀ j, P.eval (x j) = 0)
    (hx : ∀ j, x j ∈ Icc (-1:ℝ) 1) (hw : ZoneQPowers (-1) 1 w x 64) : ZoneQBase w x :=
  zoneQ_base_powers hx (zoneQ_orth_powers (by norm_num) hm hd ho hr hw)

end Selection
