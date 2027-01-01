import Run18FloorRoot

/-! Explicit slack for an arbitrary test w above the limiting threshold. -/
noncomputable section
open Real
namespace Selection

structure Floor18Margin (w z c : ℝ) : Prop where
  high : floor18Z < z
  pos : 0 < c
  low : c ≤ 1/4
  gap : c*z ≤ floor18G z
  fit : z*(1+c)^2 < w

theorem floor18_margin {w z : ℝ} (hz : floor18Z < z) (hw : z < w) :
    Floor18Margin w z (min (1/4) (min (floor18G z/z) ((w-z)/(4*z)))) := by
  let c := min (1/4) (min (floor18G z/z) ((w-z)/(4*z)))
  have hp := floor18_z_pos.trans hz
  have hg := floor18_positive hz
  have hv := sub_pos.mpr hw
  have ht : 0 < c := by unfold c;positivity
  have hl : c ≤ 1/4 := min_le_left _ _
  have hu : c ≤ min (floor18G z/z) ((w-z)/(4*z)) := min_le_right _ _
  refine ⟨hz,ht,hl,(le_div_iff₀ hp).mp (hu.trans (min_le_left _ _)),?_⟩
  have h := (le_div_iff₀ (show 0 < 4*z by positivity)).mp (hu.trans (min_le_right _ _))
  change z*(1+c)^2 < w
  linarith only [h,mul_pos (mul_pos hp ht) (show 0 < 2-c by linarith only [hl])]

theorem Floor18Margin.force {w z c S x b : ℝ} (hm : Floor18Margin w z c)
    (hb : 0 < b) (ht : b*(13/c+3)^2 < w) (hs : 0 < S)
    (hu : w ≤ b*(S+3)^2) (hx : x ≤ S+13) : x ≤ (1+c)*S ∧ z ≤ b*S^2 := by
  have hc := hm.pos
  have h : 13/c < S := by
    by_contra! he
    have ht' : b*(S+3)^2 ≤ b*(13/c+3)^2 := by gcongr
    exact ht.not_le (hu.trans ht')
  have hv := (div_lt_iff₀ hc).mp h
  have hr : S+3 ≤ (1+c)*S := by linarith only [hv]
  refine ⟨by linarith only [hx,hv],?_⟩
  apply le_of_mul_le_mul_right _ (show 0 < (1+c)^2 by positivity)
  have he : b*(S+3)^2 ≤ b*((1+c)*S)^2 := by gcongr
  exact hm.fit.le.trans (hu.trans (he.trans_eq (by ring)))

end Selection
