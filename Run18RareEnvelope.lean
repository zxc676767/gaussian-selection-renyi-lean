import Run18RareBudget

noncomputable section
open Real Finset
namespace Selection
variable {n : ℕ} {i j : Fin n} {w t k : ℝ}

theorem rare18_line (ht : 0 < t) (hk : t ≤ k) (y : ℝ) :
    exp (t*(y-k)) ≤ 1+rare18Tilt k y := by
  rcases le_total y k with h|h
  · have hh := exp_le_one_iff.mpr (mul_nonpos_of_nonneg_of_nonpos ht.le (sub_nonpos.mpr h))
    exact hh.trans (le_add_of_nonneg_right (exp_pos _).le)
  have he : exp (t*(y-k)) ≤ rare18Tilt k y := by
    rw [rare18Tilt,exp_le_exp]
    linarith only [mul_le_mul_of_nonneg_right hk (sub_nonneg.mpr h)]
  exact he.trans (le_add_of_nonneg_left zero_le_one)

theorem rare18_envelope (i j : Fin n) (hw : 0 ≤ w) (ht : 0 < t)
    (hk : ∀ y, exp (t*(y-k)) ≤ w+rare18Tilt k y) (x : Fin n → ℝ) :
    x j + (if j = i then -(0:ℝ) else -(k+t)) ≤ x i + rare18B i w t k x/t := by
  have hp (j) : 0 ≤ rare18Tilt (-t) (x i)*rare18Tilt k (x j) :=
    mul_nonneg (exp_pos _).le (exp_pos _).le
  by_cases hj : j = i
  · rw [if_pos hj,neg_zero,add_zero,hj]
    exact le_add_of_nonneg_right (div_nonneg
      (add_nonneg (mul_nonneg hw (exp_pos _).le) (sum_nonneg (fun j _ => hp j))) ht.le)
  rw [if_neg hj,←sub_le_iff_le_add',le_div_iff₀ ht]
  have he := single_le_sum (f := fun j => rare18Tilt (-t) (x i)*rare18Tilt k (x j))
    (fun j _ => hp j) (mem_erase.mpr ⟨hj,mem_univ j⟩)
  let u := (x j + -(k+t)-x i)*t
  have hh : exp u = rare18Tilt (-t) (x i) * exp (t*(x j-k)) := by
    rw [rare18Tilt,←exp_add]
    unfold u
    congr 1
    ring
  have hu : u ≤ exp u := by linarith only [add_one_le_exp u]
  refine (hu.trans_eq hh).trans ((mul_le_mul_of_nonneg_left (hk (x j)) (exp_pos _).le).trans ?_)
  rw [mul_add,mul_comm _ w]
  exact add_le_add_left he _

end Selection
