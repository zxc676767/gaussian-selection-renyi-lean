import Run18TwinInverseLocal

/-! Real analytic entropy on the entire signed line and a strictly negative derivative for positive offsets. -/
noncomputable section
open Real Set Filter
open scoped Topology
namespace Selection

variable {n k l m : ℕ} {α h u d : ℝ}

variable {x y a b : ℝ} {f g : ℝ → ℝ}

theorem twininverse18_log (hx : 0 < x) : AnalyticAt ℝ Real.log x := by
  have hd : deriv Real.exp (log x) ≠ 0 := by rw [Real.deriv_exp]; exact (exp_pos _).ne'
  have h := twininverse18_local (g:=Real.log) analyticAt_rexp hd
    (Eventually.of_forall Real.log_exp)
  rwa [exp_log hx] at h

theorem twininverse18_entropy (hk : 0 < k) (hm : 0 < m) (ha : 1 < α) (d : ℝ) :
    AnalyticAt ℝ (twinlevel18H k m α) d := by
  have hP := (scalesmooth18_result ha hk hm 0 (1/2)).reg d
  have he := (twininverse18_log (twinlevel18_pos hk hm ha d)).comp hP
  exact he.div analyticAt_const (sub_ne_zero.mpr ha.ne)

theorem twininverse18_neg (hk : 0 < k) (hm : 0 < m) (ha : 1 < α) (hd : 0 < d) :
    deriv (twinlevel18H k m α) d < 0 := by
  have hP := (scalesmooth18_result ha hk hm 0 (1/2)).reg d
  have hp := twinlevel18_pos hk hm ha d
  have hx := (hP.differentiableAt.hasDerivAt.log hp.ne').div_const (1-α)
  rw [show deriv (twinlevel18H k m α) d = _ from hx.deriv]
  exact div_neg_of_pos_of_neg
    (div_pos (scalestrict18_result hk hm 0 ha (by norm_num [Set.mem_Icc]) hd) hp)
    (sub_neg.mpr ha)

end Selection
