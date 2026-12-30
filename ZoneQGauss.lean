import ZoneQCanonical

/-! A single finite coefficient test on the nodal polynomial suffices.
Orthogonality excludes repeated nodes and identifies each node as a
weighted mean with a strictly positive denominator. -/
noncomputable section
open Polynomial MeasureTheory Set
namespace Selection

variable {a b : ℝ} {x : Fin 64 → ℝ}

theorem zoneQ_nodal_eq (x : Fin 64 → ℝ) (i : Fin 64) :
    Lagrange.nodal Finset.univ x = (X - C (x i)) * zoneQBasis x i :=
  (Finset.mul_prod_erase Finset.univ (fun j => X - C (x j)) (Finset.mem_univ i)).symm

theorem zoneQ_nodal_injective (hab : a < b)
    (ho : ZoneQOrthogonal a b (Lagrange.nodal Finset.univ x)) :
    Function.Injective x := by
  intro i j he
  by_contra hn
  have hj : j ∈ (Finset.univ : Finset (Fin 64)).erase i :=
    Finset.mem_erase.mpr ⟨Ne.symm hn, Finset.mem_univ _⟩
  let S := (Finset.univ.erase i).erase j
  let Q : Polynomial ℝ := ∏ k ∈ S, (X - C (x k))
  have hd : Q.natDegree < 64 := by
    unfold Q
    apply lt_of_le_of_lt (natDegree_prod_le _ _)
    calc
      _ ≤ ∑ _k ∈ S, (1:ℕ) := Finset.sum_le_sum fun k _ => natDegree_X_sub_C_le _
      _ < 64 := by
        unfold S
        rw [Finset.sum_const,Finset.card_erase_of_mem hj,
          Finset.card_erase_of_mem (Finset.mem_univ i)]
        simp
  have hB : zoneQBasis x i = (X - C (x i)) * Q := by
    rw [he]
    exact (Finset.mul_prod_erase _ (fun k => X - C (x k)) hj).symm
  have heq : Lagrange.nodal Finset.univ x * Q = (zoneQBasis x i)^2 := by
    rw [zoneQ_nodal_eq x i,hB]
    ring
  have h := zoneQ_orth_eval hab (by simp) ho hd
  simp_rw [← Polynomial.eval_mul,heq] at h
  exact (zoneQBasis_pos hab x i).ne' h

theorem zoneQ_nodal_range (hab : a < b)
    (ho : ZoneQOrthogonal a b (Lagrange.nodal Finset.univ x)) (i : Fin 64) :
    x i ∈ Icc a b := by
  let B := (zoneQBasis x i)^2
  have hp : 0 < ∫ t in Ioc a b, B.eval t := zoneQBasis_pos hab x i
  have hb (t : ℝ) : 0 ≤ B.eval t := by
    unfold B
    rw [Polynomial.eval_pow]
    exact sq_nonneg _
  have hi : IntegrableOn (fun t => B.eval t) (Ioc a b) :=
    (B.continuous.intervalIntegrable a b).1
  have hj : IntegrableOn (fun t : ℝ => t * B.eval t) (Ioc a b) :=
    ((continuous_id.mul B.continuous).intervalIntegrable a b).1
  have hd : (zoneQBasis x i).natDegree < 64 :=
    lt_of_le_of_lt (zoneQBasis_degree x i) (by norm_num)
  have h := zoneQ_orth_eval hab (by simp) ho hd
  have he (t : ℝ) : (Lagrange.nodal Finset.univ x).eval t * (zoneQBasis x i).eval t =
      t * B.eval t - x i * B.eval t := by
    unfold B
    rw [zoneQ_nodal_eq x i,Polynomial.eval_mul,Polynomial.eval_sub,Polynomial.eval_X,
      Polynomial.eval_C,Polynomial.eval_pow]
    ring
  simp_rw [he] at h
  rw [integral_sub hj (hi.const_mul _),integral_mul_left,sub_eq_zero] at h
  constructor
  · apply le_of_mul_le_mul_right _ hp
    rw [← h,← integral_mul_left]
    apply integral_mono_ae (hi.const_mul _) hj
    filter_upwards [ae_restrict_mem measurableSet_Ioc] with t ht
    exact mul_le_mul_of_nonneg_right ht.1.le (hb t)
  · apply le_of_mul_le_mul_right _ hp
    rw [← h,← integral_mul_left]
    apply integral_mono_ae hj (hi.const_mul _)
    filter_upwards [ae_restrict_mem measurableSet_Ioc] with t ht
    exact mul_le_mul_of_nonneg_right ht.2 (hb t)

theorem zoneQ_gauss (ho : ZoneQOrthogonal (-1) 1 (Lagrange.nodal Finset.univ x)) :
    ZoneQBase (zoneQWeight (-1) 1 x) x :=
  zoneQ_canonical (zoneQ_nodal_injective (by norm_num) ho)
    (zoneQ_nodal_range (by norm_num) ho) ho

end Selection
