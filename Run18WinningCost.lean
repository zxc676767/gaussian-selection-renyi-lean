import Run18WinningUpper
import Run18WinningLower

/-! Two nonasymptotic bounds on the self-information of a trailing win. -/
noncomputable section
open Real Set Filter
open scoped Topology
namespace Selection


def winning18C (k : ℝ) := k/(2*(k+1))

def winning18Cost (k : ℝ) (m : ℕ) (x : ℝ) :=
  shannon18L (k/(k+1)*x) + k*shannon18L (1/(k+1)*x) + (m-1:ℕ)*shannon18L 0

variable {x d : ℝ}

theorem winning18_cost (j m : ℕ) (hd : 0 ≤ d) (hx : 0 ≤ x) :
    0 < winning18V j m d x ∧
    -log (winning18V j m d x) ≤ winning18Cost ((j:ℝ)+1) m x := by
  let k := (j:ℝ)+1
  let r := 1/(k+1)*x
  have hk : 0 < k := by unfold k; positivity
  have hr : 0 ≤ r := by unfold r; positivity
  have he : x = (k+1)*r := by
    unfold r
    rw [← mul_assoc,mul_div_cancel₀ _ (by positivity),one_mul]
  have hl := winning18_lower j m hd hr he
  have hp := mul_pos (gaussianPhi_pos (-(k*r))) (mul_pos
    (pow_pos (gaussianPhi_pos (-r)) (j+1)) (pow_pos (gaussianPhi_pos 0) (m-1)))
  refine ⟨hp.trans_le hl,le_trans (neg_le_neg (log_le_log hp hl)) ?_⟩
  rw [log_mul (gaussianPhi_pos _).ne' (mul_pos (pow_pos (gaussianPhi_pos _) _)
    (pow_pos (gaussianPhi_pos _) _)).ne', log_mul (pow_pos (gaussianPhi_pos _) _).ne'
    (pow_pos (gaussianPhi_pos _) _).ne',Real.log_pow,Real.log_pow]
  have hm : k/(k+1)*x = k*r := by unfold r; ring
  simp only [winning18Cost,shannon18L,shannon18P,Nat.cast_add,Nat.cast_one,neg_zero]
  unfold k at hm
  rw [hm]
  unfold r k
  exact le_of_eq (by ring)

theorem winning18_bounds (j m : ℕ) (hd : 0 ≤ d) (hx : d ≤ x) :
    winning18C ((j:ℝ)+1)*(x-d)^2 ≤ -log (winning18V j m d x) ∧
    -log (winning18V j m d x) ≤ winning18Cost ((j:ℝ)+1) m x := by
  let k := (j:ℝ)+1
  have hk : 0 < k := by unfold k; positivity
  have hr : 0 ≤ (x-d)/(k+1) := div_nonneg (sub_nonneg.mpr hx) (by positivity)
  have he : x-d = (k+1)*((x-d)/(k+1)) := (mul_div_cancel₀ _ (by positivity)).symm
  obtain ⟨hv,hu⟩ := winning18_cost j m hd (hd.trans hx)
  have hl := log_le_log hv (winning18_upper j m hd hr he)
  rw [log_exp] at hl
  refine ⟨le_trans (le_of_eq ?_) (neg_le_neg hl),hu⟩
  unfold winning18C k
  field_simp
  ring

end Selection
