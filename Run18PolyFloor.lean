import Run18PolyFifth

/-! Comparing the two ends of the low-rate interval. -/
noncomputable section
open Real
namespace Selection

def poly18Radius (b : ℝ) := peak18Floor + 1/(b*peak18Floor) + 4*b*peak18Floor^3/3

variable {b U w f : ℝ}

theorem poly18_floor (hb : 0 < b) (h : b ≤ 0.23) (hw : 0 < w)
    (hw' : 2*b*w^2 = 1) : peak18Floor ≤ 0.77*w := by
  have h1 : 2*b*peak18Floor^2 ≤ 0.77^2 := by
    rw [peak18Floor,div_pow,sq_sqrt pi_pos.le,←mul_div_assoc,div_le_iff₀ pi_pos]
    linarith only [h,pi_gt_d2]
  have h2 : peak18Floor^2 ≤ (0.77*w)^2 := by
    apply le_of_mul_le_mul_left _ (show 0 < 2*b by positivity)
    linarith only [h1,hw']
  exact le_of_sq_le_sq h2 (by positivity)

theorem poly18_slope (hb : 0 < b) (hw : 0 < w) (hw' : 2*b*w^2 = 1)
    (hf : 0 < f) (h : f ≤ 0.77*w) (hu : f ≤ U) (hu' : U ≤ w) :
    1 + 4*b*(U^2+U*f+f^2)/3 ≤ 1/(b*U*f) := by
  have hp := hf.trans_le hu
  have ht : U^2+U*f+f^2 ≤ (1+0.77+0.77^2)*w^2 := by
    linarith only [pow_le_pow_left₀ hp.le hu' 2,pow_le_pow_left₀ hf.le h 2,
      mul_le_mul hu' h hf.le hw.le]
  have ha : 1 + 4*b*(U^2+U*f+f^2)/3 ≤ 2.58 := by
    linarith only [hw',mul_le_mul_of_nonneg_left ht hb.le]
  apply ha.trans
  rw [le_div_iff₀ (by positivity)]
  linarith only [hw',mul_le_mul_of_nonneg_left (mul_le_mul hu' h hf.le hw.le) hb.le]

theorem poly18_low (hb : 0 < b) (hm : b ≤ 0.23) (hw : 0 < w) (hw' : 2*b*w^2 = 1)
    (hu : peak18Floor ≤ U) (hu' : U ≤ w) :
    U + 1/(b*U) + 4*b*U^3/3 ≤ poly18Radius b := by
  have hf := peak18_floor_pos
  have hp := hf.trans_le hu
  have ht := poly18_slope hb hw hw' hf (poly18_floor hb hm hw hw') hu hu'
  have hi : (1/(b*U*peak18Floor))*(U-peak18Floor) =
      1/(b*peak18Floor) - 1/(b*U) := by field_simp;ring
  have hh := mul_le_mul_of_nonneg_right ht (sub_nonneg.mpr hu)
  rw [hi] at hh
  unfold poly18Radius
  linarith only [hh]

theorem poly18_compare (hb : 0 < b) (hm : b ≤ 0.23) (hw : 0 < w)
    (hw' : 2*b*w^2 = 1) : 11*w/3 ≤ poly18Radius b := by
  have hu : peak18Floor ≤ w := by linarith only [hw,poly18_floor hb hm hw hw']
  have he : 1/(b*w) = 2*w := (div_eq_iff (by positivity)).mpr (by linarith only [hw'])
  have hh := poly18_low hb hm hw hw' hu le_rfl
  rw [he] at hh
  have ht : 2*b*w^2*w = 1*w := by rw [hw']
  linarith only [hh,ht]

end Selection
