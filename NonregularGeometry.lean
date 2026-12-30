import Mathlib.Analysis.Calculus.MeanValue
import Mathlib.Analysis.SpecialFunctions.Pow.Deriv
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity

/-! The quantitative bounds on the endpoint gap y follow directly
from the derivative of the score, including when y exceeds 5. -/
noncomputable section
open Real Set
namespace Profiles

theorem scoreGapBack {k M : ℝ → ℝ} {a : ℝ}
    (hk : ∀ t, HasDerivAt k (M t) t)
    (hM : StrictAnti (fun t => M t - t)) (ha : 5 ≤ M a) {u : ℝ} (hu : 0 ≤ u) :
    5*u-u^2/2 ≤ k a-k (a-u) := by
  have hd (t : ℝ) : HasDerivAt (fun z => k a - k (a-z) - (5*z-z^2/2))
      (M (a-t) - 5 + t) t := by
    have h := hasDerivAt_id' t
    convert (((hk _).comp t (h.const_sub a)).const_sub (k a)).sub
      ((h.const_mul 5).sub ((h.pow 2).div_const 2)) using 1
    norm_num [Function.comp_def]
    ring
  have hm : MonotoneOn (fun z => k a - k (a-z) - (5*z-z^2/2)) (Ici 0) := by
    apply monotoneOn_of_deriv_nonneg (convex_Ici _)
    · exact fun t _ => (hd t).continuousAt.continuousWithinAt
    · exact fun t _ => (hd t).differentiableAt.differentiableWithinAt
    intro t ht
    rw [(hd t).deriv]
    have h : 0 ≤ t := interior_subset ht
    have hl : M a - a ≤ M (a-t) - (a-t) := hM.antitone (by linarith)
    linarith
  have hf := hm (mem_Ici.mpr le_rfl) (mem_Ici.mpr hu) hu
  norm_num at hf
  linarith

theorem scoreGapSmall {k M : ℝ → ℝ} {x y q : ℝ} (_hx : 0 < x) (hy : 0 < y)
    (hk : ∀ t, HasDerivAt k (M t) t)
    (hm : ∀ t, 0 < M t)
    (hM : StrictAnti (fun t => M t - t)) (ha : 5 ≤ M (x+y))
    (he : k (x+y) - k x = q) (hq : q ≤ 10.5) :
    y ≤ 3 ∧ 5*y-y^2/2 ≤ q := by
  have hb := strictMono_of_deriv_pos (f := k) (fun t => by rw [(hk t).deriv]; exact hm t)
  have h3 : y ≤ 3 := by
    by_contra! h
    have hh := scoreGapBack hk hM ha (by norm_num : (0:ℝ) ≤ 3)
    linarith [hb (show x < x+y-3 by linarith)]
  have h := scoreGapBack hk hM ha hy.le
  rw [add_sub_cancel_right, he] at h
  exact ⟨h3,h⟩

theorem ratioGeometry {x y q : ℝ} (hy : 0 < y) (hx : 0 < x) (ha : 3.75 ≤ x+y)
    (h : q ≤ 10.5 → y ≤ 3 ∧ 5*y-y^2/2 ≤ q) :
    (q ≤ 4 → 12*(y/x) ≤ q) ∧ (q ≤ 7 → y/x ≤ 1) ∧ (q ≤ 10.5 → y/x ≤ 4) := by
  refine ⟨?_,?_,?_⟩
  · intro hq
    have ⟨h3,hb⟩ := h (by linarith)
    have h1 : y ≤ 1 := by
      by_contra! h1
      nlinarith [mul_nonneg (sub_nonneg.mpr h1.le) (sub_nonneg.mpr h3)]
    have hw : 4.5*y ≤ q := by nlinarith
    rw [← mul_div_assoc,div_le_iff₀ hx]
    nlinarith [mul_le_mul_of_nonneg_right hw hx.le]
  · intro hq
    obtain ⟨h3,hb⟩ := h (by linarith)
    have h1 : y ≤ 1.8 := by
      by_contra! he
      nlinarith [mul_nonneg (sub_nonneg.mpr he.le) (sub_nonneg.mpr h3)]
    rw [div_le_iff₀ hx]
    linarith
  · intro hq
    rw [div_le_iff₀ hx]
    linarith [(h hq).1]

end Profiles
