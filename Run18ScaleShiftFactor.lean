import Run18ScaleShiftBound

/-! For each shift speed the distribution factor satisfies the uniform first and second derivative estimates, even at speed zero. -/
noncomputable section
open Real Set Filter
open scoped Topology
namespace Selection

variable {n k l m : ℕ} {α h u d : ℝ}

open ProbabilityTheory MeasureTheory
variable {a b x t : ℝ}

theorem scaleshift18_factor (a : ℝ) : ∃ A, ScaleJet18 (scaleshift18F a) A := by
  by_cases ha : a = 0
  · subst a
    refine ⟨0,?_⟩
    rw [show scaleshift18F 0 =
      (fun t _ => gaussianPhi t) by funext t d; simp [scaleshift18F]]
    exact scalejet18_const gaussianPhi scaleshift18_phi
  obtain ⟨M,_,_,hb⟩ := scaleenvelope18_result ha
  let A := max (scaleenvelope18M * |a|) (max (M * |a|) (M * |a| * |a|))
  refine ⟨A,le_trans (mul_nonneg scaleenvelope18_pos.le (abs_nonneg _)) (le_max_left _ _),
    fun t d => (scaleshift18_first a t d).differentiableAt,
    fun t d => (scaleshift18_second a t d).differentiableAt,
    fun _ _ => scaleshift18_phi _,fun t d => (scaleshift18_slope a t d).trans (le_max_left _ _),
    ?_,?_⟩
  · intro t d
    exact (scaleshift18_bound a t d M (hb t d)).1.trans
      (mul_le_mul_of_nonneg_right (le_trans (le_max_left _ _) (le_max_right _ _))
        (by positivity))
  intro t d
  exact (scaleshift18_bound a t d M (hb t d)).2.trans
    (mul_le_mul_of_nonneg_right (le_trans (le_max_right _ _) (le_max_right _ _))
      (by positivity))

end Selection
