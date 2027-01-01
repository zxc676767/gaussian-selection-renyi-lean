import Run18ValueSandwich

noncomputable section
open Real Set
namespace Selection

theorem value18_size : 2*barrier18C ≤ √(2*π) ∧ 1/barrier18C = √(2*π) := by
  unfold barrier18C
  rw [one_div,inv_inv,←div_eq_mul_inv]
  refine ⟨(div_le_iff₀ (by positivity)).mpr ?_,rfl⟩
  rw [←sq,sq_sqrt (by positivity)]
  linarith only [Real.pi_gt_three]

theorem value18_error {n : ℕ} [NeZero n] {p : Fin n → ℝ} {b c : ℝ}
    (hn : 2 < n) (hp : Law p) (ht : TwoMass p 1 (n-1) b c) :
    |gaussianWidth p - value18Main (barrier18K (n-1)) b| ≤ √(2*π)/barrier18K (n-1) := by
  obtain ⟨hl,hu⟩ := value18_sandwich hn hp ht
  rw [div_mul_eq_div_div,value18_size.2] at hl
  exact abs_le.mpr ⟨hl,hu.trans (div_le_div_of_nonneg_right value18_size.1 (sqrt_nonneg _))⟩

end Selection
