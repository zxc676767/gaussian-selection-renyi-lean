import ZoneQAffine
import Mathlib.Algebra.Polynomial.Eval.Degree
import Mathlib.Algebra.Polynomial.BigOperators
import Mathlib.Analysis.SpecialFunctions.Integrals

/-! A rule exact on 128 powers is exact on all polynomials of degree
at most 127. Testing squared nodal products forces strict positivity
of every weight, without a separate assumption on distinctness. -/
noncomputable section
open Polynomial MeasureTheory Set
namespace Selection

def ZoneQPowers (a b : ℝ) (w x : Fin 64 → ℝ) (d : ℕ) : Prop :=
  ∀ k < d, (∑ j, w j * (x j)^k) = (b^(k+1)-a^(k+1))/((k:ℝ)+1)

def ZoneQExact (a b : ℝ) (w x : Fin 64 → ℝ) (d : ℕ) : Prop :=
  ∀ P : Polynomial ℝ, P.natDegree < d →
    (∑ j, w j * P.eval (x j)) = ∫ t in Ioc a b, P.eval t

variable {a b : ℝ} {w x : Fin 64 → ℝ} {d : ℕ}

theorem zoneQ_exact (hab : a < b) (hm : ZoneQPowers a b w x d) :
    ZoneQExact a b w x d := by
  intro P hP
  have hi (k : ℕ) (_ : k ∈ Finset.range d) :
      IntegrableOn (fun t : ℝ => P.coeff k * t^k) (Ioc a b) :=
    ((continuous_const.mul (continuous_id.pow k)).intervalIntegrable a b).1
  simp_rw [Polynomial.eval_eq_sum_range' hP]
  rw [integral_finset_sum _ hi]
  simp only [Finset.mul_sum]
  rw [Finset.sum_comm]
  refine Finset.sum_congr rfl fun k hk => ?_
  rw [integral_mul_left,← intervalIntegral.integral_of_le hab.le,integral_pow,
    ← hm k (Finset.mem_range.mp hk),Finset.mul_sum]
  exact Finset.sum_congr rfl fun j _ => by ring

def zoneQBasis (x : Fin 64 → ℝ) (i : Fin 64) : Polynomial ℝ :=
  ∏ j ∈ Finset.univ.erase i, (X - C (x j))

theorem zoneQBasis_degree (x : Fin 64 → ℝ) (i : Fin 64) :
    (zoneQBasis x i).natDegree ≤ 63 := by
  unfold zoneQBasis
  apply (natDegree_prod_le _ _).trans
  calc
    _ ≤ ∑ _j ∈ (Finset.univ : Finset (Fin 64)).erase i, (1:ℕ) :=
      Finset.sum_le_sum fun j _ => natDegree_X_sub_C_le _
    _ = 63 := by simp [Finset.card_erase_of_mem]

theorem zoneQBasis_vanish (x : Fin 64 → ℝ) {i j : Fin 64} (h : j ≠ i) :
    (zoneQBasis x i).eval (x j) = 0 := by
  rw [zoneQBasis,Polynomial.eval_prod]
  exact Finset.prod_eq_zero (Finset.mem_erase.mpr ⟨h,Finset.mem_univ j⟩) (by simp)

theorem zoneQBasis_pos (hab : a < b) (x : Fin 64 → ℝ) (i : Fin 64) :
    0 < ∫ t in Ioc a b, ((zoneQBasis x i)^2).eval t := by
  have hp (t : ℝ) : 0 ≤ ((zoneQBasis x i)^2).eval t := by
    rw [Polynomial.eval_pow]
    exact sq_nonneg _
  have hi : IntegrableOn (fun t => ((zoneQBasis x i)^2).eval t) (Ioc a b) :=
    ((((zoneQBasis x i)^2).continuous).intervalIntegrable a b).1
  apply lt_of_le_of_ne (integral_nonneg hp)
  intro hu
  have h := (ae_restrict_iff' measurableSet_Ioc).mp
    ((integral_eq_zero_iff_of_nonneg hp hi).mp hu.symm)
  have hz : ∀ᵐ t : ℝ ∂volume, ∀ j, t ≠ x j := by
    apply ae_all_iff.mpr
    intro j
    rw [ae_iff]
    simp
  have he : ∀ᵐ t : ℝ ∂volume, t ∉ Ioc a b := by
    filter_upwards [h,hz] with t ht hn
    intro hm
    have hh : ((zoneQBasis x i)^2).eval t = 0 := ht hm
    rw [Polynomial.eval_pow,zoneQBasis,Polynomial.eval_prod] at hh
    apply (pow_ne_zero 2 _ ) hh
    exact Finset.prod_ne_zero_iff.mpr fun j _ => by simpa using sub_ne_zero.mpr (hn j)
  rw [ae_iff] at he
  simp only [not_not,setOf_mem_eq,Real.volume_Ioc,ENNReal.ofReal_eq_zero] at he
  exact (not_le_of_gt (sub_pos.mpr hab)) he

theorem zoneQ_weight_pos (hab : a < b) (he : ZoneQExact a b w x 128) (i : Fin 64) :
    0 < w i := by
  have hd : ((zoneQBasis x i)^2).natDegree < 128 := by
    rw [natDegree_pow]
    have h := zoneQBasis_degree x i
    omega
  have h := zoneQBasis_pos hab x i
  rw [← he _ hd,Finset.sum_eq_single_of_mem i (Finset.mem_univ _)] at h
  · rw [Polynomial.eval_pow] at h
    exact pos_of_mul_pos_left h (sq_nonneg _)
  intro j _ hj
  rw [Polynomial.eval_pow,zoneQBasis_vanish x hj]
  norm_num

theorem zoneQ_panel_powers (hab : a < b) (hlen : b-a ≤ 3/2)
    (hx : ∀ j, x j ∈ Icc a b) (hm : ZoneQPowers a b w x 128) : ZoneQPanel a b w x := by
  have he := zoneQ_exact hab hm
  exact ⟨hab,hlen,fun i => (zoneQ_weight_pos hab he i).le,hx,fun P hP => he P (by omega)⟩

theorem zoneQ_base_powers (hx : ∀ j, x j ∈ Icc (-1:ℝ) 1)
    (hm : ZoneQPowers (-1) 1 w x 128) : ZoneQBase w x := by
  have hab : (-1:ℝ) < 1 := by norm_num
  have he := zoneQ_exact hab hm
  refine ⟨fun i => (zoneQ_weight_pos hab he i).le,hx,?_⟩
  intro P hP
  rw [intervalIntegral.integral_of_le hab.le]
  exact he P (by omega)

end Selection
