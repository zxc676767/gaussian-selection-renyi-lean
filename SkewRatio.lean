import Mathlib.Analysis.Convex.Deriv
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

/-! The reflected log density ratio in Lemma 9.
Only twice differentiability and the strict comparison of the two
reflected curvatures are used. -/
noncomputable section
open Set
namespace Selection

theorem skew_ratio_deriv {V : ℝ → ℝ} {m : ℝ}
    (hd : Differentiable ℝ V) (z : ℝ) :
    HasDerivAt (fun t => V (m-t) - V (m+t))
      (-deriv V (m-z) - deriv V (m+z)) z := by
  have hm := (hd (m-z)).hasDerivAt.comp z ((hasDerivAt_id' z).const_sub m)
  have hp := (hd (m+z)).hasDerivAt.comp z ((hasDerivAt_id' z).const_add m)
  simpa only [Function.comp_def,mul_one,mul_neg] using hm.sub hp

theorem skew_ratio_deriv2 {V : ℝ → ℝ} {m : ℝ}
    (hd : Differentiable ℝ V) (hd' : Differentiable ℝ (deriv V)) (z : ℝ) :
    HasDerivAt (deriv (fun t => V (m-t) - V (m+t)))
      (deriv (deriv V) (m-z) - deriv (deriv V) (m+z)) z := by
  have he : deriv (fun t => V (m-t) - V (m+t)) =
      fun t => -deriv V (m-t) - deriv V (m+t) :=
    funext fun t => (skew_ratio_deriv hd t).deriv
  rw [he]
  have hm := (hd' (m-z)).hasDerivAt.comp z ((hasDerivAt_id' z).const_sub m)
  have hp := (hd' (m+z)).hasDerivAt.comp z ((hasDerivAt_id' z).const_add m)
  simpa only [Function.comp_def,mul_one,mul_neg,neg_neg] using hm.neg.sub hp

theorem skew_ratio {V : ℝ → ℝ} {m : ℝ} (hd : Differentiable ℝ V)
    (hd' : Differentiable ℝ (deriv V))
    (h : ∀ z : ℝ, 0 < z → deriv (deriv V) (m-z) < deriv (deriv V) (m+z)) :
    StrictConcaveOn ℝ (Set.Ici (0:ℝ)) (fun z => V (m-z) - V (m+z)) := by
  apply strictConcaveOn_of_deriv2_neg (convex_Ici _)
    (fun z _ => (skew_ratio_deriv hd z).continuousAt.continuousWithinAt)
  intro z hz
  rw [interior_Ici,mem_Ioi] at hz
  change deriv (deriv (fun t => V (m-t) - V (m+t))) z < 0
  rw [(skew_ratio_deriv2 hd hd' z).deriv]
  exact sub_neg.mpr (h z hz)

theorem skew_slope {g : ℝ → ℝ} (hg : StrictConcaveOn ℝ (Set.Ici (0:ℝ)) g)
    (h0 : g 0 = 0) {x y : ℝ} (hx : 0 < x) (hxy : x < y) : x*g y < y*g x := by
  have hy := hx.trans hxy
  have hb := div_pos hx hy
  have ha : 0 < 1 - x/y := sub_pos.mpr ((div_lt_one hy).mpr hxy)
  have hs := hg.2 (mem_Ici.mpr le_rfl) (mem_Ici.mpr hy.le) hy.ne
    ha hb (sub_add_cancel _ _)
  simp only [smul_eq_mul, h0, mul_zero, zero_add, div_mul_cancel₀ _ hy.ne'] at hs
  rw [div_mul_eq_mul_div,div_lt_iff₀ hy] at hs
  simpa only [mul_comm y] using hs

end Selection
