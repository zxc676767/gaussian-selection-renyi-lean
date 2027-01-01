import Upper17Point
import Upper17Eval

noncomputable section
open Real MeasureTheory ProbabilityTheory
namespace Selection

theorem upper17_eval_deriv {g : ℝ → Upper17Space} {d : ℝ}
    (h : AnalyticAt ℝ g d) (hp : ∀ t, 0 < deriv (fun x => (g x t).re) d) :
    0 < deriv (fun x => upper17Eval (pg9_normal 0) (g x)) d := by
  have hd := h.differentiableAt.hasDerivAt
  have he := (upper17Eval (pg9_normal 0)).hasFDerivAt.comp_hasDerivAt d hd
  rw [show (fun x => upper17Eval (pg9_normal 0) (g x)) = (upper17Eval (pg9_normal 0)) ∘ g
    from rfl,he.deriv,upper17_eval]
  simp only [pow_zero,mul_one]
  apply upper17_eval_pos
  intro t
  let L : Upper17Space →L[ℝ] ℝ := Complex.reCLM.comp (BoundedContinuousFunction.evalCLM ℝ t)
  have ht := hp t
  change 0 < deriv (L ∘ g) d at ht
  rw [(L.hasFDerivAt.comp_hasDerivAt d hd).deriv] at ht
  exact ht

theorem upper17_inc (k l : ℕ) {m : ℕ} (hm : 0 < m) {u : ℝ} (hu : 0 ≤ u) (d : ℝ) :
    0 < deriv (fun x => upper17Eval (pg9_normal 0) (upper17Mix k l m 0 (u*x) x)) d := by
  have h : AnalyticAt ℝ (fun x => upper17Mix k l m 0 (u*x) x) d :=
    upper17_mix_analytic k l m (analyticAt_const (v := (0:ℝ)))
      ((analyticAt_const (v := u)).mul analyticAt_id) analyticAt_id
  exact upper17_eval_deriv h (fun t => upper17_first_deriv k l hm t d hu)

theorem upper17_dec {k : ℕ} (hk : 0 < k) (l m : ℕ) {u : ℝ} (hu : u ≤ 1) (d : ℝ) :
    deriv (fun x => upper17Eval (pg9_normal 0) (upper17Mix k l m (-x) (u*x-x) 0)) d < 0 := by
  let g := fun x : ℝ => upper17Mix k l m x ((1-u)*x) 0
  let F := fun x => upper17Eval (pg9_normal 0) (g x)
  have h : AnalyticAt ℝ g (-d) :=
    upper17_mix_analytic k l m analyticAt_id ((analyticAt_const (v := 1-u)).mul analyticAt_id)
      (analyticAt_const (v := (0:ℝ)))
  have hF : HasDerivAt F (deriv F (-d)) (-d) :=
    (((upper17Eval (pg9_normal 0)).analyticAt _).comp h).differentiableAt.hasDerivAt
  have hpos : 0 < deriv F (-d) := upper17_eval_deriv h
    (fun t => upper17_last_deriv hk l m t (-d) (sub_nonneg.mpr hu))
  have he : (fun x => upper17Eval (pg9_normal 0) (upper17Mix k l m (-x) (u*x-x) 0)) =
      F ∘ (fun x => -x) := by
    funext x
    simp only [F,g,Function.comp_def,show (1-u)* -x = u*x-x by ring]
  rw [he,(hF.comp d (hasDerivAt_id' d).neg).deriv]
  linarith only [hpos]

end Selection