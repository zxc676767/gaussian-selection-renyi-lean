import Run18ScaleJetBounds
import Run18ScaleJetFirst

/-! The derivative bounds are closed under multiplication with an explicit constant. -/
noncomputable section
open Real Set Filter
open scoped Topology
namespace Selection

variable {n k l m : ℕ} {α h u d : ℝ}

variable {f g : ℝ → ℝ → ℝ} {A B : ℝ}

theorem scalejet18_mul (hf : ScaleJet18 f A) (hg : ScaleJet18 g B) :
    ScaleJet18 (fun t d => f t d * g t d) (A+B+2*A*B) := by
  have ha := hf.pos
  have hb := hg.pos
  have hle : A+B ≤ A+B+2*A*B := le_add_of_nonneg_right (by positivity)
  refine ⟨by positivity,fun t d => (hf.diff t d).mul (hg.diff t d),
    fun t d => (scalejet18_second hf hg t d).differentiableAt,?_,?_,?_,?_⟩
  · intro t d
    rw [abs_mul]
    exact (mul_le_of_le_one_right (abs_nonneg _) (hg.unit t d)).trans (hf.unit t d)
  · intro t d
    rw [scalejet18_first hf hg]
    refine (abs_add_le _ _).trans ((add_le_add ?_ ?_).trans hle)
    · rw [abs_mul]
      exact (mul_le_of_le_one_right (abs_nonneg _) (hg.unit t d)).trans (hf.slope t d)
    rw [abs_mul]
    exact (mul_le_of_le_one_left (abs_nonneg _) (hf.unit t d)).trans (hg.slope t d)
  · intro t d
    rw [scalejet18_first hf hg]
    dsimp only
    rw [mul_comm (f t d)]
    refine le_trans (scalejet18_add (scalejet18_factor (hf.first t d) (hg.unit t d)
      (by positivity)) (scalejet18_factor (hg.first t d) (hf.unit t d) (by positivity))
      (by positivity)) ?_
    rw [← add_mul]
    exact mul_le_mul_of_nonneg_right hle (by positivity)
  intro t d
  rw [(scalejet18_second hf hg t d).deriv,mul_comm (f t d)]
  have hl := scalejet18_factor (hf.second t d) (hg.unit t d) (by positivity)
  have hr := scalejet18_factor (hg.second t d) (hf.unit t d) (by positivity)
  have h := scalejet18_cross hf hg t d
  refine (scalejet18_add (scalejet18_add hl h (by positivity))
    (scalejet18_add h hr (by positivity)) (by positivity)).trans ?_
  exact le_of_eq (by ring)

end Selection
