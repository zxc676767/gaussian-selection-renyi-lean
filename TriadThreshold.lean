import Mathlib.Analysis.SpecialFunctions.Pow.Deriv
import Mathlib.Data.Real.Pi.Bounds
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith

/-! The exact transition constant. The sign calculation is separated
from the three Gaussian score identities, so the analytic premises
of the obstruction remain visible in the statement. -/
noncomputable section
open Real
namespace Selection

def triadOrder : ℝ := 2 - 4 / (3 * √3)

theorem triad_interval :
    1230199/1000000 < triadOrder ∧ triadOrder < 1230200/1000000 := by
  have hl : (17320508:ℝ)/10000000 < √3 := by
    rw [Real.lt_sqrt (by norm_num)]
    norm_num
  have hu : √3 < (17320509:ℝ)/10000000 := by
    rw [Real.sqrt_lt (by norm_num) (by norm_num)]
    norm_num
  have hp : 0 < 3 * √3 := by positivity
  unfold triadOrder
  constructor
  · rw [lt_sub_iff_add_lt, add_comm, ← lt_sub_iff_add_lt, div_lt_iff₀ hp]
    linarith
  · rw [sub_lt_comm, lt_div_iff₀ hp]
    linarith

theorem triad_identity (α : ℝ) :
    (α-1-1) * (3 / (4 * √π))^2 + (1/3) * (9 / (4*π*√3)) =
      (9 / (16*π)) * (α - triadOrder) := by
  have hpi := pi_pos
  unfold triadOrder
  rw [div_pow, mul_pow, Real.sq_sqrt pi_pos.le]
  field_simp
  ring

theorem power_second {J : ℝ → ℝ} (hpos : ∀ x, 0 < J x)
    (hJ : ∀ x, DifferentiableAt ℝ J x) {b : ℝ}
    (h₂ : HasDerivAt (deriv J) b 0) (β : ℝ) :
    HasDerivAt (deriv (fun x => J x ^ β))
      (β * J 0 ^ (β-1-1) * ((β-1) * (deriv J 0)^2 + J 0*b)) 0 := by
  have he : deriv (fun x => J x ^ β) = fun x => deriv J x * β * J x ^ (β-1) := by
    funext x
    exact ((hJ x).hasDerivAt.rpow_const (Or.inl (hpos x).ne')).deriv
  rw [he]
  have hd := (h₂.mul_const β).mul ((hJ 0).hasDerivAt.rpow_const
    (p := β-1) (Or.inl (hpos 0).ne'))
  convert hd using 1
  have hr : J 0 ^ (β-1) = J 0 ^ (β-1-1) * J 0 := by
    rw [← Real.rpow_add_one (hpos 0).ne', sub_add_cancel]
  rw [hr]
  ring


theorem triad_curvature_sign {J : ℝ → ℝ} (hpos : ∀ x, 0 < J x)
    (hJ : ∀ x, DifferentiableAt ℝ J x) (h₀ : J 0 = 1/3)
    (h₁ : HasDerivAt J (3 / (4 * √π)) 0)
    (h₂ : HasDerivAt (deriv J) (9 / (4 * π * √3)) 0)
    {α : ℝ} (ha : 1 < α) :
    let D := deriv (deriv (fun x => J x ^ (α-1))) 0
    (D < 0 ↔ α < triadOrder) ∧ (D = 0 ↔ α = triadOrder) ∧ (0 < D ↔ triadOrder < α) := by
  have he := (power_second hpos hJ h₂ (α-1)).deriv
  rw [h₁.deriv, h₀, triad_identity, ← mul_assoc] at he
  have hp : 0 < (α-1) * (1/3:ℝ)^(α-1-1-1) * (9/(16*π)) :=
    mul_pos (mul_pos (sub_pos.mpr ha) (by positivity)) (by positivity)
  dsimp only
  rw [he]
  rcases lt_trichotomy α triadOrder with hl|heq|hg
  · have hh := mul_neg_of_pos_of_neg hp (sub_neg.mpr hl)
    exact ⟨iff_of_true hh hl, iff_of_false hh.ne hl.ne, iff_of_false (not_lt_of_ge hh.le) (not_lt_of_ge hl.le)⟩
  · rw [heq, sub_self triadOrder]
    simp
  · have hh := mul_pos hp (sub_pos.mpr hg)
    exact ⟨iff_of_false (not_lt_of_ge hh.le) (not_lt_of_ge hg.le),
      iff_of_false hh.ne' hg.ne', iff_of_true hh hg⟩

end Selection
