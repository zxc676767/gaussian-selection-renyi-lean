import D17Integral
import D17Real

noncomputable section
open Set MeasureTheory Filter Complex
open scoped Topology
namespace Selection

theorem d17_G_cont : Continuous (Function.uncurry d17G) := by
  rw [continuous_iff_continuousAt]
  intro p
  let r := d17Charge p.1 p.2 + 1
  apply continuousAt_of_dominated (F := fun q : Space15 => d17I q.1 q.2)
    (bound := fun t => Real.exp r * d17Weight t)
    (Eventually.of_forall fun q => (d17_cont _ _).aestronglyMeasurable) _
    (d17_weight_int.const_mul _)
    (Eventually.of_forall fun t => by
      have h : Continuous (fun q : Space15 => d17I q.1 q.2 t) :=
        (continuous_const.mul (gauss15_cdf_cont.comp (continuous_const.add continuous_fst))).mul
          (gauss15_cdf_cont.comp (continuous_const.add continuous_snd))
      exact h.continuousAt)
  have hc : Continuous (fun q : Space15 => d17Charge q.1 q.2) := by
    unfold d17Charge
    fun_prop
  filter_upwards [hc.continuousAt.eventually (gt_mem_nhds (show d17Charge p.1 p.2 < r from
    lt_add_one _))] with q hq
  exact ae_of_all _ fun t => (d17_major q.1 q.2 t).trans
    (mul_le_mul_of_nonneg_right (Real.exp_le_exp.mpr hq.le) (d17_weight_nonneg t))

theorem d17_entire (a b u v : ℂ) :
    Differentiable ℂ (fun z => d17G (a+z*u) (b+z*v)) := by
  apply lift15_param (F := fun t z => d17I (a+z*u) (b+z*v) t) (fun z => d17_cont _ _)
  · intro t
    have hd : Differentiable ℂ gauss15Φ := fun z => (gauss15_cdf z).differentiableAt
    exact (differentiable_const _ |>.mul
      (hd.comp (show Differentiable ℂ (fun z : ℂ => t + (a+z*u)) by fun_prop))).mul
      (hd.comp (show Differentiable ℂ (fun z : ℂ => t + (b+z*v)) by fun_prop))
  intro R
  let k := ((‖a‖+R*‖u‖)^2+(‖b‖+R*‖v‖)^2)/2
  refine ⟨_,d17_weight_int.const_mul (Real.exp k),?_⟩
  intro z hz t
  apply (d17_major _ _ _).trans
  apply mul_le_mul_of_nonneg_right _ (d17_weight_nonneg t)
  apply Real.exp_le_exp.mpr
  have h (x y : ℂ) : (x+z*y).im^2 ≤ (‖x‖+R*‖y‖)^2 := by
    rw [←_root_.sq_abs]
    apply pow_le_pow_left₀ (abs_nonneg _) _ 2
    refine (abs_im_le_abs _).trans ((norm_add_le x (z*y)).trans ?_)
    rw [norm_mul]
    exact add_le_add le_rfl (mul_le_mul_of_nonneg_right hz (norm_nonneg _))
  exact div_le_div_of_nonneg_right (add_le_add (h a u) (h b v)) (by norm_num)

theorem d17_csplit (b : ℂ) :
    d17G 0 b = 2*gauss15Edge 0 b + gauss15Edge b 0 := by
  have hg : Differentiable ℂ (fun b => d17G 0 b) := by
    simpa only [mul_zero,zero_add,mul_one] using d17_entire 0 0 0 1
  have hr : Differentiable ℂ (fun b => 2*gauss15Edge 0 b + gauss15Edge b 0) :=
    fun z => (((gauss15_edge_deriv (hasDerivAt_const z 0) (hasDerivAt_id' z)).const_mul 2).add
      (gauss15_edge_deriv (hasDerivAt_id' z) (hasDerivAt_const z 0))).differentiableAt
  refine congrFun (lift15_ext hg hr ?_) b
  intro t
  have he := congrArg Complex.ofReal (d17_split t)
  rw [←d17_g_real,ofReal_add,ofReal_mul,ofReal_ofNat,←gauss15_edge_real,←gauss15_edge_real,
    ofReal_zero] at he
  exact he

end Selection