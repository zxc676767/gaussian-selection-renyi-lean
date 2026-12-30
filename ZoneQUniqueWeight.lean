import ZoneQUniqueDiv

/-! A weight can be recovered from its single node. There is no
dependence on an approximate interpolation basis or the other roots
in the scalar formula. -/
noncomputable section
open Polynomial
namespace Selection

variable {x : Fin 64 → ℝ}

theorem zoneQRodDiv_node (hx : StrictMono x) (ho : ZoneRule x) (i : Fin 64) :
    zoneQRodDiv 64 (x i) = C (zoneQRod 64 64).leadingCoeff * zoneQBasis x i := by
  have h := zoneQRodDiv_mul 64 (x i)
  have he := (zoneQ_ordered_roots hx).mp ho
  rw [← zoneQRod_value,he,map_zero,sub_zero,zoneQRod_nodal (by norm_num) hx he,
    zoneQ_nodal_eq x i] at h
  apply mul_right_cancel₀ (X_sub_C_ne_zero (x i))
  rw [h]
  ring

theorem zoneQRodDiag_node (hx : StrictMono x) (ho : ZoneRule x) (i : Fin 64) :
    zoneQRodDiag 64 (x i) ≠ 0 := by
  rw [← zoneQRodDiv_eval,zoneQRodDiv_node hx ho,Polynomial.eval_mul,Polynomial.eval_C,
    zoneQBasis,Polynomial.eval_prod]
  apply mul_ne_zero (zoneQRod_top (by norm_num))
  apply Finset.prod_ne_zero_iff.mpr
  intro j hj
  rw [Polynomial.eval_sub,Polynomial.eval_X,Polynomial.eval_C]
  exact sub_ne_zero.mpr (hx.injective.ne (Finset.mem_erase.mp hj).1.symm)

theorem zoneQ_weight_product (hx : StrictMono x) (ho : ZoneRule x) (i : Fin 64) :
    zoneQWeight (-1) 1 x i * zoneQRodDiag 64 (x i) = zoneQRodMean 64 (x i) := by
  have hd : (zoneQRodDiv 64 (x i)).natDegree ≤ 127 := by
    rw [zoneQRodDiv_node hx ho]
    exact (natDegree_C_mul_le _ _).trans ((zoneQBasis_degree x i).trans (by norm_num))
  rw [← zoneQRodDiv_mean,← zoneQRodDiv_eval,← (zoneQ_gauss ho).2.2 _ hd,
    Finset.sum_eq_single_of_mem i (Finset.mem_univ _)]
  intro j _ hj
  rw [zoneQRodDiv_node hx ho,Polynomial.eval_mul,zoneQBasis_vanish x hj,mul_zero,mul_zero]

theorem zoneQ_weight_formula (hx : StrictMono x) (ho : ZoneRule x) (i : Fin 64) :
    zoneQWeight (-1) 1 x i = zoneQRodMean 64 (x i) / zoneQRodDiag 64 (x i) :=
  (eq_div_iff (zoneQRodDiag_node hx ho i)).mpr (zoneQ_weight_product hx ho i)

theorem zoneQ_weight_interval (hx : StrictMono x) (ho : ZoneRule x) (i : Fin 64)
    (a b : ℝ) :
    zoneQWeight (-1) 1 x i ∈ Set.Icc a b ↔
      let D := zoneQRodDiag 64 (x i)
      let N := zoneQRodMean 64 (x i)
      a*D^2 ≤ N*D ∧ N*D ≤ b*D^2 := by
  let D := zoneQRodDiag 64 (x i)
  let N := zoneQRodMean 64 (x i)
  have he : zoneQWeight (-1) 1 x i * D^2 = N*D := by
    unfold D N
    rw [pow_two,← mul_assoc,zoneQ_weight_product hx ho i]
  have hp : 0 < D^2 := sq_pos_of_ne_zero (zoneQRodDiag_node hx ho i)
  change _ ↔ a*D^2 ≤ N*D ∧ N*D ≤ b*D^2
  rw [← he]
  constructor
  · exact fun h => ⟨mul_le_mul_of_nonneg_right h.1 hp.le,
      mul_le_mul_of_nonneg_right h.2 hp.le⟩
  exact fun h => ⟨le_of_mul_le_mul_right h.1 hp,le_of_mul_le_mul_right h.2 hp⟩

end Selection
