import ZoneQOrthogonal
import Mathlib.LinearAlgebra.Lagrange

/-! Compute the low-order moments from the coefficients of the Lagrange
basis, so the weights require no auxiliary integration assumptions. -/
noncomputable section
open Polynomial MeasureTheory Set
namespace Selection

def zoneQWeight (a b : ℝ) (x : Fin 64 → ℝ) (i : Fin 64) : ℝ :=
  ∑ k ∈ Finset.range 64, (Lagrange.basis Finset.univ x i).coeff k *
    ((b^(k+1)-a^(k+1))/((k:ℝ)+1))

variable {a b : ℝ} {x : Fin 64 → ℝ}

theorem zoneQ_weight_integral (hab : a < b) (hx : Function.Injective x) (i : Fin 64) :
    zoneQWeight a b x i = ∫ t in Ioc a b, (Lagrange.basis Finset.univ x i).eval t := by
  let P := Lagrange.basis Finset.univ x i
  have hdeg : P.natDegree < 64 := by
    unfold P
    rw [Lagrange.natDegree_basis hx.injOn (Finset.mem_univ i)]
    simp
  have hi (k : ℕ) (_ : k ∈ Finset.range 64) :
      IntegrableOn (fun t : ℝ => P.coeff k * t^k) (Ioc a b) :=
    ((continuous_const.mul (continuous_id.pow k)).intervalIntegrable a b).1
  change zoneQWeight a b x i = ∫ t in Ioc a b, P.eval t
  simp_rw [Polynomial.eval_eq_sum_range' hdeg]
  rw [integral_finset_sum _ hi,zoneQWeight]
  refine Finset.sum_congr rfl fun k _ => ?_
  rw [integral_mul_left,← intervalIntegral.integral_of_le hab.le,integral_pow]

theorem zoneQ_weight_exact (hab : a < b) (hx : Function.Injective x) :
    ZoneQExact a b (zoneQWeight a b x) x 64 := by
  intro P hp
  have hi (j : Fin 64) (_ : j ∈ Finset.univ) :
      IntegrableOn (fun t => P.eval (x j) * (Lagrange.basis Finset.univ x j).eval t) (Ioc a b) :=
    ((continuous_const.mul (Lagrange.basis Finset.univ x j).continuous).intervalIntegrable a b).1
  have hd : P.degree < ↑((Finset.univ : Finset (Fin 64)).card) := by
    apply lt_of_le_of_lt degree_le_natDegree
    have hp' : P.natDegree < (Finset.univ : Finset (Fin 64)).card := by simpa using hp
    exact WithBot.coe_lt_coe.mpr hp'
  have he := Lagrange.eq_interpolate (s := Finset.univ) (v := x) hx.injOn hd
  conv_rhs => rw [he]
  simp only [Lagrange.interpolate_apply,Polynomial.eval_finset_sum,Polynomial.eval_mul,
    Polynomial.eval_C]
  rw [integral_finset_sum _ hi]
  refine Finset.sum_congr rfl fun j _ => ?_
  rw [zoneQ_weight_integral hab hx,integral_mul_left,mul_comm]

theorem zoneQ_weight_powers (hab : a < b) (hx : Function.Injective x) :
    ZoneQPowers a b (zoneQWeight a b x) x 64 := by
  intro k hk
  have he := zoneQ_weight_exact hab hx (X^k) (by simpa using hk)
  simp only [eval_pow,eval_X] at he
  rwa [← intervalIntegral.integral_of_le hab.le,integral_pow] at he

theorem zoneQ_canonical (hinj : Function.Injective x) (hx : ∀ j, x j ∈ Icc (-1:ℝ) 1)
    (ho : ZoneQOrthogonal (-1) 1 (Lagrange.nodal Finset.univ x)) :
    ZoneQBase (zoneQWeight (-1) 1 x) x :=
  zoneQ_base_orth Lagrange.nodal_monic (by simp) ho
    (fun j => Lagrange.eval_nodal_at_node (Finset.mem_univ j)) hx
    (zoneQ_weight_powers (by norm_num) hinj)

end Selection
