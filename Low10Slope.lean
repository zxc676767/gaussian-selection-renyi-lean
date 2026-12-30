import Cap10Core

noncomputable section
open Set Real MeasureTheory ProbabilityTheory Filter
open scoped Topology
namespace Selection

theorem low10_log (x t : ℝ) :
    HasDerivAt (fun u => log (gaussianOmega (u-x))) (-millsL (t-x)) t := by
  have h := ((gaussianOmega_deriv (t-x)).log (gaussianOmega_pos _).ne').comp t
    ((hasDerivAt_id' t).sub_const x)
  rw [mul_div_cancel_right₀ _ (gaussianOmega_pos _).ne',mul_one] at h
  exact h

theorem low10_ratio {x y : ℝ} (h : y ≤ x) :
    Antitone (fun t => gaussianOmega (t-y)/gaussianOmega (t-x)) := by
  let g := fun t => log (gaussianOmega (t-y))-log (gaussianOmega (t-x))
  have hd (t : ℝ) : HasDerivAt g (-millsL (t-y) - -millsL (t-x)) t :=
    (low10_log y t).sub (low10_log x t)
  have ha : Antitone g := by
    apply antitone_of_deriv_nonpos (fun t => (hd t).differentiableAt)
    intro t
    rw [(hd t).deriv]
    exact sub_nonpos.mpr (neg_le_neg (millsL_strict.monotone (sub_le_sub_left h _)))
  intro a b hab
  have he := exp_le_exp.mpr (ha hab)
  simp only [g,exp_sub,exp_log (gaussianOmega_pos _)] at he
  exact he

theorem low10_secant {x y a b : ℝ} (h : a < b) :
    ∃ t ∈ Ioo a b, (osc9Z y b-osc9Z y a)/(osc9Z x b-osc9Z x a) =
      gaussianOmega (t-y)/gaussianOmega (t-x) := by
  obtain ⟨t,ht,he⟩ := exists_ratio_hasDerivAt_eq_ratio_slope
    (osc9Z y) (fun t => gaussianOmega (t-y)) h (pg9_Z y).1.continuousOn
    (fun t _ => osc9_zdiff y t) (osc9Z x) (fun t => gaussianOmega (t-x))
    (pg9_Z x).1.continuousOn (fun t _ => osc9_zdiff x t)
  refine ⟨t,ht,(div_eq_div_iff (sub_pos.mpr (osc9_zmono x h)).ne' (gaussianOmega_pos _).ne').mpr ?_⟩
  rw [mul_comm (gaussianOmega (t-y))]
  exact he.symm

theorem low10_factor {x y a b c : ℝ} (hy : y ≤ x) (hab : a < b) (hbc : b < c) :
    (osc9Z y c-osc9Z y b)*(osc9Z x b-osc9Z x a) ≤
      (osc9Z y b-osc9Z y a)*(osc9Z x c-osc9Z x b) := by
  obtain ⟨t,ht,he⟩ := low10_secant (x := x) (y := y) hab
  obtain ⟨u,hu,hf⟩ := low10_secant (x := x) (y := y) hbc
  apply (div_le_div_iff₀ (sub_pos.mpr (osc9_zmono x hbc)) (sub_pos.mpr (osc9_zmono x hab))).mp
  rw [he,hf]
  exact low10_ratio hy (ht.2.trans hu.1).le

end Selection
