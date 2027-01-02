import Run18DilationDecay
import Run18DilationChange

/-! A discrete comparison for the excess of the penalized maximum.
Neither a continuous interpolation in the multiplicity nor
differentiation under an integral is needed. -/
noncomputable section
open MeasureTheory ProbabilityTheory Real Set Filter
open scoped Topology
namespace Selection


variable {m l : ℕ} {x y d a b : ℝ}

def dilation18V (m : ℕ) (x : ℝ) := ∫ t, dilation18Area m x t

theorem dilation18_decrease (m : ℕ) (hx : 0 ≤ x) (hy : x ≤ y) :
    dilation18V m y ≤ dilation18V m x := by
  apply integral_mono (dilation18_area m (hx.trans hy)) (dilation18_area m hx)
  intro t
  exact mul_le_mul_of_nonneg_left (sub_le_sub_left
    (pow_le_pow_left₀ (gaussianPhi_pos _).le
      (gaussianPhi_mono (add_le_add (le_refl t) hy)) _) _) (gaussianPhi_pos _).le

theorem dilation18_discrete (hm : 0 < m) (hl : m < l) (hx : 0 < x)
    (hy : x+2*(log ((l:ℝ)/m)/x) ≤ y) : dilation18V l y ≤ dilation18V m x := by
  obtain ⟨hd,he⟩ := dilation18_scale hm hl hx
  have hp : 0 ≤ x+2*(log ((l:ℝ)/m)/x) := by positivity
  exact (dilation18_decrease l hp hy).trans
    (dilation18_change hm hl hd.le he (dilation18_area m hx.le) (dilation18_area l hp))

theorem dilation18_compare (hm : 0 < m) (hl : m < l) (hx : 0 < x)
    (ha : (1+2*log ((l:ℝ)/m)/x^2)*b < a) :
    ∃ y, x < y ∧ dilation18V l y + y*b < dilation18V m x + x*a := by
  let y := x+2*(log ((l:ℝ)/m)/x)
  have hd := (dilation18_scale hm hl hx).1
  have ht : x < y := lt_add_of_pos_right _ (by positivity)
  have he : y*b = x*((1+2*log ((l:ℝ)/m)/x^2)*b) := by
    unfold y
    field_simp
    ring
  exact ⟨y,ht,add_lt_add_of_le_of_lt (dilation18_discrete hm hl hx le_rfl)
    (he.trans_lt (mul_lt_mul_of_pos_left ha hx))⟩

end Selection
