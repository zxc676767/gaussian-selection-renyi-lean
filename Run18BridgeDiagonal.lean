import Run18TurnScale
import GaussianExtrema

/-! An isotropic comparison model and its squared increments. -/
noncomputable section
open MeasureTheory ProbabilityTheory Real Set Filter
open scoped Topology
namespace Selection


variable {n : ℕ}

def bridge18Diag (n : ℕ) (s : ℝ) (i j : Fin n) := if i = j then s else 0

theorem bridge18_diag (s : ℝ) (z : Fin n → ℝ) (i : Fin n) :
    gibbs18Lin (bridge18Diag n s) z i = s*z i := by
  simp [gibbs18Lin, bridge18Diag, ite_mul]

theorem bridge18_inc (s : ℝ) (i j : Fin n) :
    gibbs18Inc (bridge18Diag n s) i j = if i = j then 0 else 2*s^2 := by
  by_cases h : i = j
  · simp [h,gibbs18Inc]
  have he (l : Fin n) :
      (bridge18Diag n s i l - bridge18Diag n s j l)^2 =
        (if i = l then s^2 else 0) + if j = l then s^2 else 0 := by
    by_cases e : i = l
    · subst l
      simp [bridge18Diag,Ne.symm h]
    by_cases f : j = l
    · subst l
      simp [bridge18Diag,h]
    simp [bridge18Diag,e,f]
  simp [gibbs18Inc,he,Finset.sum_add_distrib,h,two_mul]

def bridge18Scale (D : ℝ) := D / √2

theorem bridge18_pos {D : ℝ} (hd : 0 < D) : 0 < bridge18Scale D := by
  unfold bridge18Scale
  positivity

theorem bridge18_normalize (D : ℝ) : 2*(bridge18Scale D)^2 = D^2 := by
  rw [bridge18Scale, div_pow, Real.sq_sqrt (by norm_num : (0:ℝ) ≤ 2)]
  ring

end Selection
