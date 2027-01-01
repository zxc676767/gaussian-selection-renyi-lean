import Seed18Near

/-! Bounds for the Shannon variation when mass is transferred
between two positive atoms and to a new atom. -/
noncomputable section
open Real Set
namespace Selection

variable {x y D d s : ℝ}

theorem grow18_log (hx : 0 < x) (hy : 0 < y) :
    y*log y - x*log x ≤ (y-x)*(1+log x) + (y-x)^2/x := by
  have h := mul_le_mul_of_nonneg_left (log_le_sub_one_of_pos (div_pos hy hx)) hy.le
  rw [log_div hy.ne' hx.ne'] at h
  calc
    _ = y*(log y-log x)+(y-x)*log x := by ring
    _ ≤ y*(y/x-1)+(y-x)*log x := add_le_add h le_rfl
    _ = _ := by field_simp; ring

theorem grow18_entropy (hx : 0 < x) (hy : 0 < y)
    (hD : 0 ≤ D) (he : D = 0 → x = y) :
    ∃ C : ℝ, 1 ≤ C ∧ ∀ d s : ℝ, 0 ≤ d → s ∈ Icc (0:ℝ) 1 → d+s < y →
      (x+d)*log (x+d) + (y-d-s)*log (y-d-s) - (x*log x + y*log y)
        ≤ C*(D*d+d^2+s) := by
  let C := max (max 1 ((log x-log y)/D)) (max (1/x+2/y) (2/y-(1+log y)))
  have h₁ : (log x-log y)/D ≤ C := le_max_of_le_left (le_max_right _ _)
  have h₂ : 1/x+2/y ≤ C := le_max_of_le_right (le_max_left _ _)
  have h₃ : 2/y-(1+log y) ≤ C := le_max_of_le_right (le_max_right _ _)
  have h₄ : log x-log y ≤ C*D := by
    rcases hD.eq_or_lt with h|h
    · rw [he h.symm,←h,sub_self,mul_zero]
    exact (div_le_iff₀ h).mp h₁
  refine ⟨C,le_max_of_le_left (le_max_left _ _),?_⟩
  intro d s hd hs ht
  have hsq : (d+s)^2 ≤ 2*d^2+2*s := by
    nlinarith only [sq_nonneg (d-s),mul_le_mul_of_nonneg_right hs.2 hs.1]
  have hx' := grow18_log hx (add_pos_of_pos_of_nonneg hx hd)
  have hy' := grow18_log hy (show 0 < y-d-s by linarith only [ht])
  have hb : (d+s)^2/y ≤ (2/y)*d^2+(2/y)*s := by
    convert div_le_div_of_nonneg_right hsq hy.le using 1
    ring
  rw [add_sub_cancel_left] at hx'
  rw [show y-d-s-y = -(d+s) by ring,neg_sq] at hy'
  rw [show d^2/x = (1/x)*d^2 by ring] at hx'
  linarith only [hx',hy',hb,mul_le_mul_of_nonneg_right h₄ hd,
    mul_le_mul_of_nonneg_right h₂ (sq_nonneg d),mul_le_mul_of_nonneg_right h₃ hs.1]

end Selection
