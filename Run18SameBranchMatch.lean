import Run18SameBranchOpen
import Run18MergerResult

/-! Analytic matching of opposite orientations across their common uniform limit. -/
noncomputable section
open Real Set Filter
open scoped Topology
namespace Selection

variable {n k l m : ℕ} {α h u d : ℝ}

variable {x y a b : ℝ} {f g q : ℝ → ℝ}


theorem samebranch18_match (ha : 1 < α) (hm : 0 < m) :
    ∃ g : ℝ → ℝ, AnalyticAt ℝ g 0 ∧ g 0 = 0 ∧
      ∀ᶠ x in 𝓝 (0:ℝ), 0 < x → 0 < g x ∧
        twinlevel18H 1 m α (g x) = twinlevel18H m 1 α x := by
  let P := orbit11Power 1 0 m α (1/2)
  have hp : AnalyticAt ℝ P 0 := (scalesmooth18_result ha zero_lt_one hm 0 (1/2)).reg 0
  let F : ℝ → ℝ := fun t => P t - P 0
  have hf : AnalyticAt ℝ F 0 := hp.sub analyticAt_const
  have hp' : ∀ x > 0, 0 < F x := fun x hx =>
    sub_pos.mpr ((twinlevel18_shape zero_lt_one hm).power_strict ha
      (mem_Ici.mpr le_rfl) (mem_Ici.mpr hx.le) hx)
  have hn : ∀ x > 0, 0 < F (-x) := by
    intro x hx
    dsimp only [F,P]
    rw [twinray18_power 1 m α (-x),twinray18_power 1 m α 0,neg_neg,neg_zero]
    exact sub_pos.mpr ((twinlevel18_shape hm zero_lt_one).power_strict ha
      (mem_Ici.mpr le_rfl) (mem_Ici.mpr hx.le) hx)
  obtain ⟨g,hg,hz,he⟩ := merger18_result hf (sub_self _) hp' hn
  refine ⟨g,hg,hz,?_⟩
  filter_upwards [he] with x hx hx'
  obtain ⟨hpos,eq⟩ := hx hx'
  change P (g x) - P 0 = P (-x) - P 0 at eq
  have hv : P (g x) = P (-x) := by linarith only [eq]
  refine ⟨hpos,?_⟩
  rw [twinlevel18_reflect m 1 α x]
  exact congrArg (fun t : ℝ => log t / (1-α)) hv

end Selection
