import MillsBarrier
import MillsPolynomial

/-! Signs of the third determinant and the auxiliary polynomial E,
without asymptotic Taylor expansions or endpoint interval arithmetic. -/
noncomputable section
open Filter
open scoped Topology
namespace Selection

def millsB (x : ℝ) := barrierB ((millsL x)^2) (millsV x)
def millsE (x : ℝ) := barrierE ((millsL x)^2) (millsV x)

theorem millsB_eq (x : ℝ) : millsB x = 4*(millsV x)^3 - millsE x := by
  unfold millsB millsE barrierB barrierE
  ring

theorem millsE_left : Tendsto millsE atBot (𝓝 0) := by
  have hv := millsV_left_limit
  have hl := millsL_left_limit
  unfold millsE barrierE
  simpa using ((hv.pow 2).const_mul 2).sub
    (((tendsto_const_nhds (x := (1:ℝ))).sub hv).mul ((hl.pow 2).sub hv))

theorem millsB_left : Tendsto millsB atBot (𝓝 0) := by
  simp_rw [show millsB = fun t => 4*(millsV t)^3 - millsE t from funext millsB_eq]
  simpa using ((millsV_left_limit.pow 3).const_mul 4).sub millsE_left

theorem millsE_diff : Differentiable ℝ millsE := by
  have hv : Differentiable ℝ millsV := fun x => (millsV_deriv x).differentiableAt
  have hl : Differentiable ℝ millsL := fun x => (millsL_deriv x).differentiableAt
  exact (differentiable_const _ |>.mul (hv.pow 2)).sub
    (((differentiable_const _).sub hv).mul ((hl.pow 2).sub hv))

theorem millsB_diff : Differentiable ℝ millsB := by
  rw [show millsB = fun t => 4*(millsV t)^3 - millsE t from funext millsB_eq]
  have hv : Differentiable ℝ millsV := fun x => (millsV_deriv x).differentiableAt
  exact ((differentiable_const _).mul (hv.pow 3)).sub millsE_diff

theorem millsE_scaled (x : ℝ) : millsL x * deriv millsE x =
    (1-millsV x)*(((millsL x)^2-millsV x)*(1+(millsL x)^2)-2*(millsV x)^2) := by
  have hv := millsV_deriv x
  have hd := ((hv.pow 2).const_mul 2).sub
    ((hv.const_sub 1).mul (((millsL_deriv x).pow 2).sub hv))
  change millsL x * deriv (fun t => 2*(millsV t)^2 -
    (1-millsV t)*((millsL t)^2-millsV t)) x = _
  rw [hd.deriv]
  unfold millsQ millsV
  ring

theorem millsB_scaled (x : ℝ) : millsL x * deriv millsB x =
    (1-millsV x)*(2*(millsV x)^2 - ((millsL x)^2-millsV x)*
      (1+(millsL x)^2-12*(millsV x)^2)) := by
  rw [show millsB = fun t => 4*(millsV t)^3 - millsE t from funext millsB_eq,
    ((((millsV_deriv x).pow 3).const_mul 4).sub (millsE_diff x).hasDerivAt).deriv,
    mul_sub, millsE_scaled]
  unfold millsQ millsV
  ring

theorem millsB_pos (x : ℝ) : 0 < millsB x := by
  apply left_sign_principle millsB_diff millsB_left _ x
  intro t hn
  apply pos_of_mul_pos_right _ (millsL_pos t).le
  rw [millsB_scaled]
  exact barrierB_sign (millsV_pos t) (millsV_lt_one t) (sub_pos.mp (millsQ_pos t)) hn

theorem millsE_pos (x : ℝ) : 0 < millsE x := by
  apply left_sign_principle millsE_diff millsE_left _ x
  intro t hn
  apply pos_of_mul_pos_right _ (millsL_pos t).le
  rw [millsE_scaled]
  exact barrierE_sign (millsV_pos t) (millsV_lt_one t) (sub_pos.mp (millsQ_pos t)) hn

end Selection
