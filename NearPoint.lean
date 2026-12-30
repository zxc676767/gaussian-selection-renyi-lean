import NearChord
import NearMatch

/-! A bounded test function for the tilted one-factor law. The pointwise
inequality gives a curvature floor after one integration by parts. -/
noncomputable section
open Real Set
namespace Selection

def nearStein (r : ℝ) := r / nearH r

def nearSteinD (r : ℝ) := (1-r^2/9) / (nearH r)^2

theorem nearStein_deriv (r : ℝ) : HasDerivAt nearStein (nearSteinD r) r := by
  have hh := (nearH_pos r).ne'
  unfold nearStein nearSteinD
  convert (hasDerivAt_id' r).div (((((hasDerivAt_id' r).pow 2).div_const 9)).const_add 1)
    hh using 1
  unfold nearH
  ring

theorem nearStein_bound (r : ℝ) : |nearStein r| ≤ 2 ∧ |nearSteinD r| ≤ 1 := by
  have h := nearH_pos r
  unfold nearStein nearSteinD
  rw [abs_le,abs_le,le_div_iff₀ h,div_le_iff₀ h,le_div_iff₀ (sq_pos_of_pos h),
    div_le_iff₀ (sq_pos_of_pos h)]
  unfold nearH
  constructor
  · constructor <;> linarith only [sq_nonneg (r-2.25),sq_nonneg (r+2.25)]
  constructor <;> linarith only [sq_nonneg r,sq_nonneg (r^2)]

theorem near_mode {s : ℝ} (hs : 0 ≤ s) :
    ∃ z ∈ Icc 0 s, millsL z = gaussianOmega (z-s) := by
  have hL : Continuous millsL :=
    continuous_iff_continuousAt.mpr fun t => (millsL_deriv t).continuousAt
  have hw : Continuous gaussianOmega :=
    continuous_iff_continuousAt.mpr fun t => (gaussianOmega_deriv t).continuousAt
  have h0 : millsL 0 - gaussianOmega (0-s) ≤ 0 := by
    rw [sub_nonpos,millsL,zero_add]
    exact gaussianOmega_strictAnti.antitone (by linarith)
  have h1 : 0 ≤ millsL s - gaussianOmega (s-s) := by
    rw [sub_nonneg,sub_self]
    simpa only [millsL,zero_add] using millsL_strict.monotone hs
  obtain ⟨z,hz,he⟩ := intermediate_value_Icc hs (hL.sub
    (hw.comp (continuous_id.sub continuous_const))).continuousOn
      (show (0:ℝ) ∈ Icc _ _ from ⟨h0,h1⟩)
  exact ⟨z,hz,sub_eq_zero.mp he⟩

theorem near_increment_control (s z r : ℝ) (hz : z ∈ Icc 0 s) :
    let a := millsL (z+r) - millsL z
    let b := gaussianOmega (z-s) - gaussianOmega (z+r-s)
    r^2 ≤ r*(a+b) ∧ 0 ≤ (a*nearH r-0.16*r) * (b*nearH r-0.16*r) := by
  have hz' := sub_nonpos.mpr hz.2
  dsimp only
  rw [show z+r-s = z-s+r by ring]
  have hle : z-s ≤ z := sub_le_self _ (hz.1.trans hz.2)
  rcases le_total 0 r with hr|hr
  · have hh := near_omega_inc hr hle
    dsimp only at hh
    have hl := (near_left_growth z hz.1 r hr).2
    rw [sub_neg_eq_add] at hl
    have hR := (near_right_growth (z-s) hz' r hr).1
    constructor
    · unfold millsL
      linarith only [mul_le_mul_of_nonneg_right hh hr]
    exact mul_nonneg (by linarith only [hl]) (sub_nonneg.mpr hR)
  have hr' := neg_nonneg.mpr hr
  have hh := near_omega_inc hr' (show z-s+r ≤ z+r by linarith)
  change gaussianOmega (z-s+r+ -r)-gaussianOmega (z-s+r) ≤
    gaussianOmega (z+r+ -r)-gaussianOmega (z+r) at hh
  rw [show z-s+r+ -r = z-s by ring,show z+r+ -r = z by ring] at hh
  have hl := (near_left_growth z hz.1 (-r) hr').1
  rw [sub_neg_eq_add,show nearH (-r) = nearH r from by simp [nearH]] at hl
  have hR := (near_right_growth (z-s) hz' (-r) hr').2
  rw [neg_neg,show nearH (-r) = nearH r from by simp [nearH]] at hR
  constructor
  · unfold millsL
    linarith only [mul_le_mul_of_nonneg_right hh hr']
  exact mul_nonneg_of_nonpos_of_nonpos (by linarith only [hl]) (by linarith only [hR])

theorem near_stein_algebra {a b r : ℝ} (hh : r^2 ≤ r*(a+b))
    (hprod : 0 ≤ (a*nearH r-0.16*r)*(b*nearH r-0.16*r)) :
    1 ≤ 10*a*b + nearSteinD r - (a+b)*nearStein r := by
  have h := nearH_pos r
  have hH : 1 ≤ nearH r := by unfold nearH; exact le_add_of_nonneg_right (by positivity)
  have hu : r^2/3 + r*(a+b) ≤ 10*a*b*nearH r := by
    apply le_of_mul_le_mul_right _ h
    linarith only [hprod,mul_le_mul_of_nonneg_right hh h.le,
      mul_le_mul_of_nonneg_left hH (sq_nonneg r),sq_nonneg r]
  have hv : (1-nearSteinD r)*nearH r ≤ r^2/3 := by
    apply le_of_mul_le_mul_right _ h
    rw [mul_assoc,← sq,sub_mul,nearSteinD,div_mul_cancel₀ _ (sq_pos_of_pos h).ne']
    unfold nearH
    linarith only [sq_nonneg (r^2)]
  apply le_of_mul_le_mul_right _ h
  rw [sub_mul,mul_assoc (a+b),nearStein,div_mul_cancel₀ _ h.ne']
  linarith only [hu,hv]

theorem near_stein_point (s z t : ℝ) (hz : z ∈ Icc 0 s)
    (he : millsL z = gaussianOmega (z-s)) :
    1 ≤ 10*nearProduct s (millsL z) t + nearSteinD (t-z) +
      (gaussianOmega (t-s) - millsL t)*nearStein (t-z) := by
  have h := near_increment_control s z (t-z) hz
  dsimp only at h
  rw [show z+(t-z) = t by ring] at h
  have hu := near_stein_algebra h.1 h.2
  rw [← he] at hu
  unfold nearProduct
  linarith only [hu]

end Selection
