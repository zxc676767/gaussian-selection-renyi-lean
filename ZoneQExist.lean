import ZoneQGauss
import ZoneQRodrigues

/-! A 64-node Gaussian rule on the reference interval exists. Its nodes
are strictly ordered and interior, and all weights are positive. -/
noncomputable section
open Polynomial MeasureTheory Set
namespace Selection

theorem zoneQ_orth_of_integral {P : Polynomial ℝ} (hd : P.natDegree = 64)
    (ho : ∀ k : ℕ, k < 64 → (∫ t in (-1:ℝ)..1, P.eval t * t^k) = 0) :
    ZoneQOrthogonal (-1) 1 P := by
  intro k hk
  have hab : (-1:ℝ) ≤ 1 := by norm_num
  have hi (i : ℕ) (_ : i ∈ Finset.range 65) :
      IntegrableOn (fun t : ℝ => P.coeff i * t^i * t^k) (Ioc (-1) 1) :=
    (((continuous_const.mul (continuous_id.pow i)).mul
      (continuous_id.pow k)).intervalIntegrable (-1) 1).1
  have hl : P.natDegree < 65 := by omega
  have he := ho k hk
  rw [intervalIntegral.integral_of_le hab] at he
  simp_rw [Polynomial.eval_eq_sum_range' hl,Finset.sum_mul] at he
  rw [integral_finset_sum _ hi] at he
  rw [← he]
  refine Finset.sum_congr rfl fun i _ => ?_
  simp_rw [mul_assoc,← pow_add]
  rw [integral_mul_left,← intervalIntegral.integral_of_le hab,integral_pow]

theorem zoneQ_exists_ordered :
    ∃ x : Fin 64 → ℝ, StrictMono x ∧ (∀ i, x i ∈ Ioo (-1:ℝ) 1) ∧
      ZoneQOrthogonal (-1) 1 (Lagrange.nodal Finset.univ x) := by
  obtain ⟨x,hx,hi,he⟩ := zoneQRod_nodes 64
  refine ⟨x,hx,hi,zoneQ_orth_of_integral (by simp) ?_⟩
  exact fun _ hk => zoneQRod_nodal_orth (by norm_num) hx he hk

theorem zoneQ_exists_strict :
    ∃ w x : Fin 64 → ℝ, StrictMono x ∧ (∀ i, x i ∈ Ioo (-1:ℝ) 1) ∧
      (∀ i, 0 < w i) ∧ ZoneQBase w x := by
  obtain ⟨x,hx,hi,ho⟩ := zoneQ_exists_ordered
  have hab : (-1:ℝ) < 1 := by norm_num
  have he := zoneQ_orth_exact hab Lagrange.nodal_monic (by simp) ho
    (fun j => Lagrange.eval_nodal_at_node (Finset.mem_univ j))
    (zoneQ_weight_powers hab hx.injective)
  exact ⟨zoneQWeight (-1) 1 x,x,hx,hi,zoneQ_weight_pos hab he,zoneQ_gauss ho⟩

theorem zoneQ_exists_base : ∃ w x : Fin 64 → ℝ, ZoneQBase w x := by
  obtain ⟨w,x,_,_,_,h⟩ := zoneQ_exists_strict
  exact ⟨w,x,h⟩

end Selection
