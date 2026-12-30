import ChordRatio

/-! The remaining control of the middle and left defects when the
first gap is small and the second gap is unbounded. -/
noncomputable section
open Real
namespace Profiles

theorem nonreg_middle_small {Λ β p x S : ℝ} (hb : 0 < β) (hp : 0 < p) (hx : 0 < x)
    (hS : 0 < S) (hd : 1 < Λ*S) (hsec : β*x = Λ*(exp (β*p)-1))
    (hl : 0.39*x ≤ p) (hu : S*x ≤ p+x^2/2) :
    Λ*S-1 ≤ 1.3*x := by
  have hΛ : 0 < Λ := pos_of_mul_pos_left (by linarith : 0 < Λ*S) hS.le
  have h1 := mul_le_mul_of_nonneg_left (add_one_le_exp (β*p)) hΛ.le
  have h2 : Λ*p ≤ x := by
    apply le_of_mul_le_mul_left _ hb
    linarith
  apply le_of_mul_le_mul_right _ hp
  linarith [mul_le_mul_of_nonneg_left h2 hS.le, mul_le_mul_of_nonneg_left hl hx.le,
    sq_nonneg x]

theorem nonreg_left_small {β d p B : ℝ} (hb : 0 < β) (hb' : β ≤ 1/4)
    (hp : 0 < p) (hd : 0 < d) (hB : d/chordR (β*p) ≤ B) :
    (1-p)*d ≤ exp (-((1-β)*p))*B := by
  have hh : 1-p ≤ 1/chordF β p := by
    refine le_trans ?_ (chordF_inv_lower hb (by linarith) hp)
    unfold chordSlope
    linarith [mul_pos hb hp]
  refine le_trans (mul_le_mul_of_nonneg_right hh hd.le) ?_
  refine le_trans ?_ (mul_le_mul_of_nonneg_left hB (exp_pos _).le)
  rw [chordF, exp_neg]
  have h : 0 < chordR (β*p) := chordR_pos (mul_pos hb hp)
  field_simp

end Profiles
