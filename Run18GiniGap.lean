import Run18GiniFit

/-! A lower bound for the product of the normalized cost and the total
square-root scale. In particular a bounded cost prevents collapse to zero. -/
noncomputable section
open Real Set Filter
open scoped Topology
namespace Selection

variable {b h u z y : ℝ}

theorem gini18_square (hb : 0 ≤ b) (hy : 0 ≤ y) (hu : 0 ≤ u) :
    floor18A (y+u)+b ≤ (√u+√y+√b)^2 := by
  have ha : floor18A (y+u) ≤ (y+u)/2 := by
    unfold floor18A
    linarith only [add_one_le_exp (-(y+u)/2)]
  rw [add_sq,add_sq,sq_sqrt hb,sq_sqrt hu,sq_sqrt hy]
  linarith only [ha,hu,hy,show 0 ≤ 2*√u*√y by positivity,
    show 0 ≤ 2*(√u+√y)*√b by positivity]

theorem Gini18Fit.gap (s : Gini18Fit b h u z y) (hb : 0 < b) :
    gini18C/2 ≤ (gini18C/2+13)*z*(√u+√y+√b) := by
  have hc := gini18_pos
  have hz := s.zpos
  have hs := gini18_square hb.le s.ypos.1 s.upos
  have hh := mul_le_mul_of_nonneg_left s.lower (show 0 ≤ gini18C/2 by positivity)
  apply le_of_mul_le_mul_right _ (show 0 < √u+√y+√b by positivity)
  have hm := mul_le_mul_of_nonneg_left hs (show 0 ≤ (gini18C/2+13)*z by positivity)
  linarith only [hm,hh,s.mass]

end Selection
