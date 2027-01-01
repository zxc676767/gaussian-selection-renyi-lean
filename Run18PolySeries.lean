import Run18PolyCost

/-! Isolate the constant term and the positive remainder in the
logarithm of the elementary dimension test. -/
noncomputable section
open Real
namespace Selection

def poly18Constant := 11*peak18Floor^2/6 + log (√(2*π)/peak18Floor)
def poly18Main (b : ℝ) := π/(8*b^2) + 1/b - log b + poly18Constant
def poly18Error (b : ℝ) := 4*b*peak18Floor^4/3 + 8*b^2*peak18Floor^6/9 +
    log (1+b*peak18Floor^2+4*b^2*peak18Floor^4/3)

variable {b : ℝ}

theorem poly18_square (hb : 0 < b) :
    (poly18Radius b)^2/2 = π/(8*b^2) + 1/b + 11*peak18Floor^2/6 +
      4*b*peak18Floor^4/3 + 8*b^2*peak18Floor^6/9 := by
  have hf := peak18_floor_pos
  have hq : π/(8*b^2) = 1/(2*b^2*peak18Floor^2) := by
    rw [peak18Floor,div_pow,sq_sqrt pi_pos.le]
    field_simp
    ring_nf
    exact Or.inl trivial
  rw [hq,poly18Radius]
  field_simp
  ring

theorem poly18_expansion (hb : 0 < b) :
    log (rankElementary (poly18Radius b)) = poly18Main b + poly18Error b := by
  have hf := peak18_floor_pos
  have ht := poly18_positive hb
  have hp : poly18Radius b * √(2*π) = (√(2*π)/peak18Floor)*
      (1+b*peak18Floor^2+4*b^2*peak18Floor^4/3)/b := by
    rw [poly18Radius]
    field_simp
    ring
  rw [rankElementary,log_mul (by positivity) (exp_pos _).ne',log_exp,
    poly18_square hb,hp,log_div (by positivity) hb.ne',log_mul (by positivity) (by positivity)]
  unfold poly18Main poly18Constant poly18Error
  ring

theorem poly18_error (hb : 0 < b) (h : b ≤ 0.23) :
    0 < poly18Error b ∧ poly18Error b < 4.5*b := by
  have hf := peak18_floor_pos
  have hs : 1 < 1+b*peak18Floor^2+4*b^2*peak18Floor^4/3 :=
    (lt_add_of_pos_right _ (by positivity)).trans (lt_add_of_pos_right _ (by positivity))
  unfold poly18Error
  have hl := log_pos hs
  refine ⟨by positivity,?_⟩
  have ha (k : ℕ) := pow_le_pow_left₀ hf.le poly18_constants.1 k
  have ht : b^2 ≤ 0.23*b := by linarith only [mul_le_mul_of_nonneg_right h hb.le]
  have hu (k : ℕ) := mul_le_mul ht (ha k) (by positivity) (by positivity)
  have hv (k : ℕ) := mul_le_mul_of_nonneg_left (ha k) hb.le
  linarith only [log_le_sub_one_of_pos (zero_lt_one.trans hs),hu 4,hu 6,hv 2,hv 4,hb]

end Selection
