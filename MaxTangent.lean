import FullSupport

/-! A tangent half-space contained in the entropy cap. For a nonuniform
law of full support it has a strictly feasible probability vector. -/
noncomputable section
namespace Selection
variable {n : ℕ} {p q : Fin n → ℝ} {α : ℝ}

def powerLinear (α : ℝ) (p q : Fin n → ℝ) := ∑ i, p i ^ (α-1) * q i

theorem powerLinear_affine (α : ℝ) (p q r : Fin n → ℝ) (a b : ℝ) :
    powerLinear α p (a • q + b • r) = a * powerLinear α p q + b * powerLinear α p r := by
  simp only [powerLinear, Pi.add_apply, Pi.smul_apply, smul_eq_mul, mul_add,
    Finset.sum_add_distrib, Finset.mul_sum]
  congr 1 <;> apply Finset.sum_congr rfl <;> intros <;> ring

theorem tangent_cap (ha : 1 < α) (hp : Law p) (hq : Law q)
    (h : powerLinear α p p ≤ powerLinear α p q) :
    entropy α q ≤ entropy α p := by
  have ht : ∑ i, p i ^ α + α * (powerLinear α p q - powerLinear α p p) ≤ ∑ i, q i ^ α := by
    unfold powerLinear
    rw [← Finset.sum_sub_distrib, Finset.mul_sum, ← Finset.sum_add_distrib]
    apply Finset.sum_le_sum
    intro i _
    rw [← mul_sub, ← mul_assoc]
    exact power_tangent ha (hp.1 i) (hq.1 i)
  apply div_le_div_of_nonpos_of_le (sub_nonpos.mpr ha.le)
  exact Real.log_le_log (power_sum_pos hp α)
    (le_trans (le_add_of_nonneg_right (mul_nonneg (by linarith) (sub_nonneg.mpr h))) ht)

theorem tangent_strict_feasible (ha : 1 < α) (hp : Law p) (hpos : ∀ i, 0 < p i)
    (hh : entropy α p < Real.log n) : ∃ r, Law r ∧ powerLinear α p p < powerLinear α p r := by
  by_contra! h
  have hu (i : Fin n) : p i ^ (α-1) ≤ powerLinear α p p := by
    let r := fun j : Fin n => if j = i then (1:ℝ) else 0
    have hr : Law r := ⟨fun j => by dsimp [r]; split <;> norm_num, by simp [r]⟩
    simpa [powerLinear, r, mul_ite] using h r hr
  have he : ∑ i, p i ^ (α-1) * p i = ∑ i, powerLinear α p p * p i := by
    rw [← Finset.mul_sum, hp.2, mul_one]
    rfl
  have hconst (i : Fin n) : p i ^ (α-1) = powerLinear α p p := by
    apply mul_right_cancel₀ (hpos i).ne'
    exact (Finset.sum_eq_sum_iff_of_le (fun j _ =>
      mul_le_mul_of_nonneg_right (hu j) (hp.1 j))).mp he i (Finset.mem_univ i)
  apply hh.ne
  rw [entropy_eq_log_iff hp ha]
  intro i
  have heq (j : Fin n) : p j = p i :=
    (Real.strictMonoOn_rpow_Ici_of_exponent_pos (sub_pos.mpr ha)).injOn
      (hp.1 j) (hp.1 i) ((hconst j).trans (hconst i).symm)
  have ht : (n:ℝ) * p i = 1 := by
    calc
      _ = ∑ _j : Fin n, p i := by simp [nsmul_eq_mul]
      _ = ∑ j, p j := Finset.sum_congr rfl fun j _ => (heq j).symm
      _ = 1 := hp.2
  exact eq_inv_of_mul_eq_one_right ht

end Selection
