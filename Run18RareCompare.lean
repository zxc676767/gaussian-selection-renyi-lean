import Run18RareBox

noncomputable section
open Real
namespace Selection

variable {n : ℕ} [NeZero n] {b h c D u v C : ℝ} {p : Fin n → ℝ} {i : Fin n}

theorem rare18_increment (hd : 0 ≤ D) (hu : D ≤ u) :
    floor18A u ≤ floor18A D+(u-D)/2 := by
  have he := add_one_le_exp (-(u-D)/2)
  have hl := mul_le_mul_of_nonneg_left he (exp_pos (-D/2)).le
  rw [←exp_add,show -D/2+ -(u-D)/2 = -u/2 by ring] at hl
  have hm := exp_le_one_iff.mpr (show -D/2 ≤ 0 by linarith only [hd])
  unfold floor18A
  linarith only [hl,mul_le_mul_of_nonneg_right hm (sub_nonneg.mpr hu)]

theorem Rare18Box.lower (s : Rare18Box b h p i c)
    (hD : rare18T b h = D) (hd : 0 < D) (hc : 0 ≤ C)
    (hh : √b*gaussianWidth p ≤ C*rare18Q b h) :
    √(floor18U (n-1) b) + √D - 8*√b ≤
      C * (floor18A (D+floor18U (n-1) b) + rare18Error b/2 + b) := by
  have hb := s.pars.order.1
  have hn := s.size
  obtain ⟨ht,hl,hu,_,he⟩ := s.band
  rw [hD] at hl hu
  have hk : 0 ≤ floor18U (n-1) b :=
    mul_nonneg (by positivity) (log_nonneg (by exact_mod_cast (show 1 ≤ n-1 by omega)))
  have hm := rare18_increment (add_nonneg hd.le hk) (add_le_add_right hl (floor18U (n-1) b))
  have hs := mul_le_mul_of_nonneg_left (s.atom.rare18_row hn s.half.le) (sqrt_nonneg b)
  have h1 : √(floor18U (n-1) b) = √b*barrier18K (n-1) := by
    rw [floor18U,show 2*b*log (↑(n-1 : ℕ):ℝ) = b*(2*log (↑(n-1 : ℕ):ℝ)) by ring,
      sqrt_mul hb.le,barrier18K]
  have h2 := sqrt_le_sqrt hl
  rw [rare18_sqrt hb] at h2
  apply le_of_mul_le_mul_left _ ht.1
  refine le_trans ?_ ((hs.trans hh).trans ?_)
  · rw [h1]
    linarith only [mul_le_mul_of_nonneg_left h2 ht.1.le]
  rw [mul_left_comm (1-p i) C]
  exact mul_le_mul_of_nonneg_left (he.trans (mul_le_mul_of_nonneg_left
    (by linarith only [hm,hu]) ht.1.le)) hc

end Selection
