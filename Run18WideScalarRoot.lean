import Run18CenterLawBase

/-! Rational bounds at the positive horizon, obtained directly from its defining equation. -/
noncomputable section
open Real Set Filter
open scoped Topology
namespace Selection

variable {ι : Type*} {F : Filter ι} {b : ι → ℝ} {u h x t y m s : ℝ}

variable {n : ℕ} {p : Fin (n+1) → ℝ} {j : Fin (n+1)}

variable {r g f : ι → ℝ} {N : ι → ℕ}

variable {a ε : ℝ} {l : ℕ}

theorem widescalar18_root : 7/6 < horizon18Z := by
  by_contra! he
  have hl := horizon18_root.1
  have ht := mul_le_mul_of_nonneg_right (Real.add_one_le_exp (1-horizon18Z))
    (exp_pos horizon18Z).le
  rw [← exp_add,sub_add_cancel,horizon18_root.2.1] at ht
  nlinarith only [ht,Real.exp_one_lt_d9,he,hl,
    mul_nonneg (sub_nonneg.mpr hl.le) (sub_nonneg.mpr he)]

theorem widescalar18_y :
    exp (-horizon18Z) ≤ 3/10 ∧ 7/10 ≤ centerlaw18L ∧
    horizon18Z*exp (-horizon18Z) = centerlaw18L/2 := by
  have he : exp (-horizon18Z)*(1+2*horizon18Z) = 1 := by
    rw [←horizon18_root.2.1,←exp_add,neg_add_cancel,exp_zero]
  have hl := mul_le_mul_of_nonneg_left widescalar18_root.le (exp_pos (-horizon18Z)).le
  unfold centerlaw18L
  exact ⟨by linarith only [he,hl],by linarith only [he,hl],by linarith only [he]⟩

end Selection
