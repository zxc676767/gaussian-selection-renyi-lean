import Run18MixTwo
import Run18FloorRough

/-! A pair estimate valid at every price, including repeated labels. -/
noncomputable section
open Real Set MeasureTheory
namespace Selection

def gini18C := √2 * bin18G (1/2)

theorem gini18_pos : 0 < gini18C := by
  obtain ⟨v,hv⟩ := bin18_inverse (by norm_num : (1:ℝ)/2 ∈ Ioo (0:ℝ) 1)
  rw [gini18C,←hv,bin18_profile,barrier18_pdf]
  exact mul_pos (by positivity) (mul_pos value18_constant (exp_pos _))

variable {n : ℕ} [NeZero n] {p : Fin n → ℝ}

theorem gini18_pair (a : Fin n → ℝ) (i j : Fin n) :
    a i + a j + 2*gini18C - (if j = i then 2*gini18C else 0) ≤
      2*surplus (gaussianSpace n) (fun i x => x i) a := by
  have ht := mix18_two_price i j a
  by_cases h : j = i
  · subst j
    simp only [if_true,sub_self,max_self,sub_zero,integral_zero,add_zero] at ht ⊢
    linarith only [ht]
  have hv := mix18_minor (by norm_num : (1:ℝ)/2 ∈ Ioo (0:ℝ) 1) (a j-a i)
  rw [←mix18_two_int (Ne.symm h)] at hv
  rw [if_neg h,gini18C]
  linarith only [ht,hv]

end Selection
