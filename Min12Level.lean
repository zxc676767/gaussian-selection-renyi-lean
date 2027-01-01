import Min12Equiv
import Min12Shift

noncomputable section
open Set Real MeasureTheory Filter ProbabilityTheory
open scoped Topology
namespace Selection

variable {x y t m : ℝ}

theorem min12_A_bound (x y : ℝ) : min12A x y ≤ 1 := by
  rw [min12A,←tri8_mass_eval,tri8Mass,←integral_gaussianPDFReal_eq_one 0 one_ne_zero]
  refine integral_mono (tri8_phi_mul (tri8_phi_mul (integrable_gaussianPDFReal 0 1) x) (x+y))
    (integrable_gaussianPDFReal 0 1) (fun z => ?_)
  have hp := gaussianPDFReal_nonneg 0 1 z
  exact (mul_le_of_le_one_right (mul_nonneg hp (gaussianPhi_pos _).le)
    (gaussianPhi_le_one _)).trans (mul_le_of_le_one_right hp (gaussianPhi_le_one _))

def min12Level (x y m t : ℝ) :=
  let a := min12A x y
  let b := min12B x y
  let c := min12C x y
  let e := min12X x y
  let f := min12Y x y
  let g := min12Z x y
  let D := min12Det e f g
  min12Shift (D*(y^2/a)) (D*(x^2/c)) (D*((x+y)^2/b)) (min12U e f g x y)
    (min12V e f g x y) (log (a/b)) (log (b/c)) (-log b) (m*(x*y*(x+y))^2) t

set_option maxHeartbeats 900000 in
theorem min12_level_identity (hx : 0 < x) (hy : 0 < y) (ht : 0 < t) (m : ℝ) :
    min12Level x y m t * (min12B x y)^t =
      (m-hess12Test x y t)*(x*y*(x+y))^2 := by
  obtain ⟨hc,hcb,hba,_⟩ := min12_ordered hx hy
  have hb := hc.trans hcb
  have hp := log_pos ((one_lt_div hb).mpr hba)
  have hq := log_pos ((one_lt_div hc).mpr hcb)
  have h₁ : exp (t*(-log (min12B x y))) * (min12B x y)^t = 1 := by
    rw [rpow_def_of_pos hb,←exp_add,show t*(-log (min12B x y))+log (min12B x y)*t = 0 by ring,
      exp_zero]
  have h₂ : t*Min12Trial x y t*(min12B x y)^t = min12Witness x y t :=
    min12_symmetric hba hcb hc hx hy ht _ _ _
  have hn : (x*y*(x+y))^2 ≠ 0 := by positivity
  rw [min12_hess_test hx hy,sub_mul,div_mul_cancel₀ _ hn]
  dsimp only [min12Level,min12Shift,min12Chain]
  rw [← min12_F_scale hp hq ht,add_mul,mul_assoc (m * (x*y*(x+y))^2),h₁,mul_one]
  change t*Min12Trial x y t*(min12B x y)^t + _ = _
  rw [h₂]
  ring

theorem min12_level_nonpos (hx : 0 < x) (hy : 0 < y) (ht : 0 < t)
    (h : m ≤ hess12Test x y t) : min12Level x y m t ≤ 0 := by
  obtain ⟨hc,hcb,_⟩ := min12_ordered hx hy
  apply le_of_mul_le_mul_right _ (rpow_pos_of_pos (hc.trans hcb) t)
  rw [min12_level_identity hx hy ht,zero_mul]
  exact mul_nonpos_of_nonpos_of_nonneg (sub_nonpos.mpr h) (sq_nonneg _)

theorem min12_level_strict (hx : 0 < x) (hy : 0 < y) (ht : 0 < t)
    (h : min12Level x y m t < 0) : m < hess12Test x y t := by
  obtain ⟨hc,hcb,_⟩ := min12_ordered hx hy
  have hh := mul_neg_of_neg_of_pos h (rpow_pos_of_pos (hc.trans hcb) t)
  rw [min12_level_identity hx hy ht] at hh
  exact sub_neg.mp (neg_of_mul_neg_left hh (sq_nonneg _))

end Selection
