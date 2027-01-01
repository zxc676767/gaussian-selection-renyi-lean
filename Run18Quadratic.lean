import Run18Envelope

/-! Elementary inversion of the cost bound. This keeps both competing
branches of the maximum. -/
noncomputable section
open Real Set
namespace Selection

def run18Root (u v w : ℝ) := (√(v^2+4*u*w)-v)/(2*u)
def run18Quadratic := 2+18/π

variable {u v w b : ℝ}

theorem run18_root_pos (hu : 0 < u) (hv : 0 < v) (hw : 0 < w) : 0 < run18Root u v w := by
  have hh : v < √(v^2+4*u*w) := (lt_sqrt hv.le).mpr (lt_add_of_pos_right _ (by positivity))
  exact div_pos (sub_pos.mpr hh) (by positivity)

theorem run18_root_iff (hu : 0 < u) (hv : 0 < v) (hw : 0 < w) (hb : 0 < b) :
    b ≤ run18Root u v w ↔ u*b^2+v*b ≤ w := by
  rw [run18Root,le_div_iff₀ (by positivity : 0 < 2*u),le_sub_iff_add_le,
    le_sqrt (by positivity) (by positivity)]
  constructor
  · intro h
    apply le_of_mul_le_mul_left _ (by positivity : 0 < 4*u)
    linarith only [h]
  intro h
  linarith only [mul_le_mul_of_nonneg_left h (by positivity : 0 ≤ 4*u)]

theorem run18_cost_eq (hb : 0 < b) :
    peak18Cost b = max (π/8 + (run18Quadratic*b^2 + (13/4)*b))
      (2*b^2 + (33/4)*b) := by
  let x := 3*b*peak18Floor + √π/2
  let y := 4*√b
  have hf := peak18_floor_pos
  have hx : 0 ≤ x := by unfold x; positivity
  have hy : 0 ≤ y := by unfold y; positivity
  have hu : 2*b^2+b/4+x^2/2 = π/8 + (run18Quadratic*b^2 + (13/4)*b) := by
    have he : 2 * (3*b*peak18Floor) * (√π/2) = 6*b := by
      rw [peak18Floor]
      field_simp
      ring
    unfold x run18Quadratic
    rw [add_sq,he,mul_pow,peak18Floor,div_pow,div_pow,sq_sqrt pi_pos.le]
    ring
  have hv : 2*b^2+b/4+y^2/2 = 2*b^2+(33/4)*b := by
    rw [show y = 4*√b from rfl,mul_pow,sq_sqrt hb.le]
    ring
  rw [←hu,←hv]
  change 2*b^2+b/4+(max x y)^2/2 = _
  rcases le_total x y with h|h
  · rw [max_eq_right h,max_eq_right (add_le_add le_rfl
      (div_le_div_of_nonneg_right (pow_le_pow_left₀ hx h 2) (by norm_num)))]
  rw [max_eq_left h,max_eq_left (add_le_add le_rfl
    (div_le_div_of_nonneg_right (pow_le_pow_left₀ hy h 2) (by norm_num)))]

end Selection
