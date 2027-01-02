import Run18TailMassLeader

/-! Strict reversal between the power sum and Rényi entropy at a common order. -/
noncomputable section
open Real Set Filter
open scoped Topology
namespace Selection

variable {n k l : ℕ} {p q : Fin n → ℝ} {a b c d x y u v s t h z w : ℝ}
variable {ι : Type*} {F : Filter ι} {f g : ι → ℝ}

theorem ordgap18_entropy (hu : 0 < u) (hp : Law p) (hq : Law q) :
    (∑ i, (p i)^(1+u)) < ∑ i, (q i)^(1+u) ↔ entropy (1+u) q < entropy (1+u) p := by
  rw [tailmass18_power hp hu rfl,tailmass18_power hq hu rfl,exp_lt_exp,neg_lt_neg_iff,
    mul_lt_mul_iff_of_pos_left hu]

end Selection
