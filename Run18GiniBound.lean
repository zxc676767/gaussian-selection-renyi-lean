import Run18GiniPair

/-! Average the price bound for two independent labels with the given
marginal. The diagonal contributes exactly the collision probability. -/
noncomputable section
open Real Set MeasureTheory Finset
namespace Selection

variable {n : ℕ} [NeZero n] {p : Fin n → ℝ}

theorem gini18_line (hp : Law p) (a : Fin n → ℝ) (i : Fin n) :
    a i + (∑ j, p j*a j) + 2*gini18C - p i*(2*gini18C) ≤
      2*surplus (gaussianSpace n) (fun i x => x i) a := by
  have hh := Finset.sum_le_sum (s := Finset.univ)
    (fun j _ => mul_le_mul_of_nonneg_left (gini18_pair a i j) (hp.1 j))
  simp only [mul_sub,mul_add,mul_ite,mul_zero,Finset.sum_sub_distrib,Finset.sum_add_distrib,
    ←Finset.sum_mul,hp.2,one_mul,Finset.sum_ite_eq',Finset.mem_univ,if_true] at hh
  exact hh

theorem gini18_lower (hp : Law p) :
    gini18C*(1-∑ i, (p i)^2) ≤ gaussianWidth p := by
  apply le_csInf (Set.range_nonempty _)
  rintro _ ⟨a,rfl⟩
  have hh := Finset.sum_le_sum (s := Finset.univ)
    (fun i _ => mul_le_mul_of_nonneg_left (gini18_line hp a i) (hp.1 i))
  simp only [mul_sub,mul_add,Finset.sum_sub_distrib,Finset.sum_add_distrib,
    ←mul_assoc,←Finset.sum_mul,hp.2,one_mul] at hh
  rw [cost]
  change _ ≤ surplus (gaussianSpace n) (fun i x => x i) a - _
  simp only [sq]
  linarith only [hh]

end Selection
