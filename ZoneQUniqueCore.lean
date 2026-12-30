import ZoneQExist
import Mathlib.Order.WellFounded

/-! An exact rule forces its nodal polynomial to be orthogonal.
Integrating a test polynomial against one cardinal basis polynomial
then recovers a single weighted value. -/
noncomputable section
open Polynomial Set
namespace Selection

variable {w x v y : Fin 64 → ℝ}

theorem zoneQ_base_orthogonal (h : ZoneQBase w x) :
    ZoneQOrthogonal (-1) 1 (Lagrange.nodal Finset.univ x) := by
  apply zoneQ_orth_of_integral (by simp)
  intro k hk
  let P : Polynomial ℝ := Lagrange.nodal Finset.univ x * X^k
  have hd : P.natDegree ≤ 127 := by
    unfold P
    apply (natDegree_mul_le).trans
    rw [Lagrange.natDegree_nodal,Finset.card_univ,Fintype.card_fin,natDegree_X_pow]
    omega
  have he := h.2.2 P hd
  simp only [P,Polynomial.eval_mul,Polynomial.eval_pow,Polynomial.eval_X,
    Lagrange.eval_nodal_at_node (Finset.mem_univ _),zero_mul,mul_zero,Finset.sum_const_zero] at he
  exact he.symm

theorem zoneQ_base_injective (h : ZoneQBase w x) : Function.Injective x :=
  zoneQ_nodal_injective (by norm_num) (zoneQ_base_orthogonal h)

theorem zoneQ_base_pos (h : ZoneQBase w x) (i : Fin 64) : 0 < w i := by
  have hab : (-1:ℝ) < 1 := by norm_num
  apply zoneQ_weight_pos (x := x) hab _ i
  intro P hp
  rw [← intervalIntegral.integral_of_le hab.le]
  exact h.2.2 P (by omega)

theorem zoneQ_base_test (h : ZoneQBase w x) {P : Polynomial ℝ} (hp : P.natDegree ≤ 64)
    (i : Fin 64) :
    (∫ t in (-1:ℝ)..1, (P * Lagrange.basis Finset.univ x i).eval t) =
      w i * P.eval (x i) := by
  have hi := zoneQ_base_injective h
  have hd : (P * Lagrange.basis Finset.univ x i).natDegree ≤ 127 := by
    apply (natDegree_mul_le).trans
    rw [Lagrange.natDegree_basis hi.injOn (Finset.mem_univ _),Finset.card_univ,Fintype.card_fin]
    omega
  rw [← h.2.2 _ hd,Finset.sum_eq_single_of_mem i (Finset.mem_univ i)]
  · rw [Polynomial.eval_mul,Lagrange.eval_basis_self hi.injOn (Finset.mem_univ i),mul_one]
  intro j hj hij
  rw [Polynomial.eval_mul,Lagrange.eval_basis_of_ne hij.symm hj,mul_zero,mul_zero]

theorem zoneQ_base_weight (h : ZoneQBase w x) : w = zoneQWeight (-1) 1 x := by
  funext i
  have hab : (-1:ℝ) < 1 := by norm_num
  rw [zoneQ_weight_integral hab (zoneQ_base_injective h),← intervalIntegral.integral_of_le hab.le]
  simpa only [one_mul,Polynomial.eval_one,mul_one] using
    (zoneQ_base_test h (P := 1) (by simp) i).symm

theorem zoneQ_base_entry (h : ZoneQBase w x) (h' : ZoneQBase v y) (i : Fin 64) :
    ∃ j, x i = y j := by
  let P := Lagrange.nodal Finset.univ y
  have hp : P.natDegree ≤ 64 := by simp [P]
  have hi := zoneQ_base_injective h
  have hd : (P * Lagrange.basis Finset.univ x i).natDegree ≤ 127 := by
    apply (natDegree_mul_le).trans
    rw [Lagrange.natDegree_basis hi.injOn (Finset.mem_univ _),Finset.card_univ,Fintype.card_fin]
    omega
  have he := zoneQ_base_test h hp i
  rw [← h'.2.2 _ hd,Finset.sum_eq_zero] at he
  · have hz : P.eval (x i) = 0 := (mul_eq_zero.mp he.symm).resolve_left (zoneQ_base_pos h i).ne'
    by_contra! hn
    exact Lagrange.eval_nodal_not_at_node (fun j _ => hn j) hz
  intro j hj
  rw [Polynomial.eval_mul,show P.eval (y j) = 0 from Lagrange.eval_nodal_at_node hj,
    zero_mul,mul_zero]

theorem zoneQ_base_range (h : ZoneQBase w x) (h' : ZoneQBase v y) : range x = range y := by
  apply Set.Subset.antisymm
  · rintro _ ⟨i,rfl⟩
    obtain ⟨j,hj⟩ := zoneQ_base_entry h h' i
    exact ⟨j,hj.symm⟩
  rintro _ ⟨i,rfl⟩
  obtain ⟨j,hj⟩ := zoneQ_base_entry h' h i
  exact ⟨j,hj.symm⟩

theorem zoneQ_base_ordered (hx : StrictMono x) (hy : StrictMono y)
    (h : ZoneQBase w x) (h' : ZoneQBase v y) : x = y :=
  (hx.range_inj hy).mp (zoneQ_base_range h h')

end Selection
