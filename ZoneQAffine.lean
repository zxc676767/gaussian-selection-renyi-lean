import ZoneQPanel
import Mathlib.Algebra.Polynomial.Degree.Lemmas

/-! It suffices to certify one rule on the reference interval. Each
physical panel uses the same nodes and weights after affine transport. -/
noncomputable section
open Polynomial MeasureTheory Set
namespace Selection

def ZoneQBase (w x : Fin 64 → ℝ) : Prop :=
  (∀ j, 0 ≤ w j) ∧ (∀ j, x j ∈ Icc (-1:ℝ) 1) ∧
    ∀ P : Polynomial ℝ, P.natDegree ≤ 127 →
      (∑ j, w j * P.eval (x j)) = ∫ t in (-1:ℝ)..1, P.eval t

theorem zoneQ_affine {w x : Fin 64 → ℝ} (h : ZoneQBase w x)
    {a b : ℝ} (hab : a < b) (hw : b-a ≤ 3/2) :
    ZoneQPanel a b (fun j => (b-a)/2*w j) (fun j => (b-a)/2*x j + (b+a)/2) := by
  let r := (b-a)/2
  let s := (b+a)/2
  have hr : 0 ≤ r := by unfold r;linarith only [hab]
  have ha : r*(-1) + s = a := by unfold r s;ring
  have hb : r*1 + s = b := by unfold r s;ring
  refine ⟨hab,hw,fun j => mul_nonneg hr (h.1 j),?_,?_⟩
  · intro j
    change r*x j+s ∈ Icc a b
    exact ⟨ha.symm.trans_le (add_le_add (mul_le_mul_of_nonneg_left (h.2.1 j).1 hr) le_rfl),
      (add_le_add (mul_le_mul_of_nonneg_left (h.2.1 j).2 hr) le_rfl).trans_eq hb⟩
  intro P hd
  let L : Polynomial ℝ := C r * X + C s
  have hL : L.natDegree ≤ 1 := by
    unfold L
    apply (natDegree_add_le _ _).trans
    exact max_le ((natDegree_C_mul_le _ _).trans (by simp)) (by simp)
  have hP : (P.comp L).natDegree ≤ 127 := by
    rw [natDegree_comp]
    exact (Nat.mul_le_mul hd hL).trans (by decide)
  have he := h.2.2 (P.comp L) hP
  simp only [L,eval_comp,eval_add,eval_mul,eval_C,eval_X] at he
  have hu := intervalIntegral.smul_integral_comp_mul_add (a := (-1:ℝ)) (b := 1)
    (fun t => P.eval t) r s
  rw [smul_eq_mul,ha,hb,intervalIntegral.integral_of_le hab.le] at hu
  change (∑ j, r*w j * P.eval (r*x j+s)) = _
  simp_rw [mul_assoc r,← Finset.mul_sum,he,hu]

end Selection
