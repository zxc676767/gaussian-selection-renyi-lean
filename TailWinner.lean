import GaussianBoxes
import Winner

/-! A missing coordinate may have arbitrarily large advantage on an event
of positive probability where a specified active coordinate wins. -/
noncomputable section
open Set MeasureTheory
namespace Selection

variable {n : ℕ} [NeZero n] {i k : Fin n} {p : Fin n → ℝ}

theorem tail_winner (c : Fin n → ℝ) (hi : 0 < p i) (hk : p k = 0) (L : ℝ) :
    ∃ T : Set (Fin n → ℝ), MeasurableSet T ∧ 0 < (gaussianSpace n T).toReal ∧
      ∀ x ∈ T, rule p (fun l (y : Fin n → ℝ) => y l) c x = i ∧ L ≤ x k - x i := by
  have hik : i ≠ k := fun h => hi.ne' ((congrArg p h).trans hk)
  let a := fun l => if l = k then L + 1 - c i else
      if l = i then -c i else -1 - c l
  let T := univ.pi fun l => Ioo (a l) (a l + 1)
  refine ⟨T, MeasurableSet.univ_pi (fun _ => measurableSet_Ioo),
    gaussian_box_pos a (fun l => a l+1) (fun l => lt_add_one _), ?_⟩
  intro x hx
  have hxi := mem_univ_pi.mp hx i
  have hxk := mem_univ_pi.mp hx k
  simp only [mem_Ioo, a, if_neg hik, if_pos rfl, if_true] at hxi hxk
  refine ⟨champ_eq_iff.mpr (.inl ⟨hi, ?_⟩), by linarith⟩
  intro l hl hli
  have hlk : l ≠ k := fun h => hl.ne' ((congrArg p h).trans hk)
  have hxl := mem_univ_pi.mp hx l
  simp only [mem_Ioo, a, if_neg hlk, if_neg hli] at hxl
  change x l + c l < x i + c i
  linarith

end Selection
