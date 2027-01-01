import Run18ValueSlope
import Run18ValueDeficit
import Run18BinaryLaw

/-! A one-sided deviation bound for the entire shifted maximum.
No independence between a selected label and its competitors is assumed. -/
noncomputable section
open MeasureTheory ProbabilityTheory Real Finset
namespace Selection

variable {n : ℕ} [NeZero n]

def value18A (i : Fin n) (a : Fin n → ℝ) :=
  (∑ j ∈ univ.erase i, a j) / (↑(n-1 : ℕ) : ℝ)

theorem value18_erase (i : Fin n) (a : Fin n → ℝ) (t : ℝ) :
    (gaussianSpace n {x | bin18Max a x < t}).toReal ≤
      ∏ j ∈ univ.erase i, gaussianPhi (t + -a j) := by
  rw [bin18_max_distribution,←Finset.mul_prod_erase _ _ (mem_univ i)]
  exact mul_le_of_le_one_left (prod_nonneg fun _ _ => (gaussianPhi_pos _).le)
    (gaussianPhi_lt_one _).le

theorem value18_exponential (hn : 1 < n) (i : Fin n) (a : Fin n → ℝ) (v u : ℝ) :
    (gaussianSpace n {x | bin18Max a x < v + value18A i a - u}).toReal ≤
      exp (-(((↑(n-1 : ℕ) : ℝ)*gaussianOmega v)*u)) := by
  have hm : (↑(n-1 : ℕ) : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (by omega)
  refine (value18_erase i a _).trans ((value18_product _ _ v _).trans_eq ?_)
  rw [card_erase_of_mem (mem_univ i),card_univ,Fintype.card_fin]
  unfold value18A
  congr 1
  rw [show ∀ s : ℝ, v+s-u-v = s-u by intro s; ring,
    mul_sub (↑(n-1 : ℕ) : ℝ),mul_div_cancel₀ _ hm]
  ring

theorem value18_deficit_bound (hn : 1 < n) (i : Fin n) (a : Fin n → ℝ) (v : ℝ) :
    (∫ x, max (v + value18A i a - bin18Max a x) 0 ∂gaussianSpace n) ≤
      1/((↑(n-1 : ℕ) : ℝ)*gaussianOmega v) :=
  value18_deficit (bin18_max_int a)
    (mul_pos (Nat.cast_pos.mpr (by omega)) (gaussianOmega_pos _)) _
    (fun u _ => value18_exponential hn i a v u)

end Selection
