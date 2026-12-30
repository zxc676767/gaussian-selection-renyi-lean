import Mathlib.Analysis.SpecialFunctions.Pow.Deriv
import Mathlib.Analysis.Calculus.LocalExtr.Basic
import Mathlib.Analysis.Calculus.MeanValue
import Mathlib.Analysis.Calculus.Deriv.Slope
import Mathlib.Analysis.Calculus.LocalExtr.Rolle
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Ring
import Mathlib.Tactic.Positivity

/-! A crossing lemma for the critical numerator of the secant test.
Only continuity and negative derivatives at the zeros are required. -/
noncomputable section
open Filter Set Real
open scoped Topology
namespace Selection

theorem neg_crossing {f : ℝ → ℝ} {x y : ℝ} (hxy : x < y)
    (hc : ContinuousOn f (Icc x y)) (hx : f x < 0)
    (hd : ∀ z ∈ Icc x y, f z = 0 → deriv f z < 0) : f y < 0 := by
  by_contra! hy
  let S := {z | z ∈ Icc x y ∧ f z = 0}
  have hS : IsCompact S := isCompact_Icc.of_isClosed_subset
    (isClosed_Icc.isClosed_eq hc continuousOn_const) (fun _ hz => hz.1)
  obtain ⟨r, hr, hr0⟩ := intermediate_value_Icc hxy.le hc (show (0 : ℝ) ∈ _ from ⟨hx.le, hy⟩)
  obtain ⟨z, hz⟩ := hS.exists_isLeast ⟨r, hr, hr0⟩
  obtain ⟨⟨hxz, hzy⟩, hz0⟩ := hz.1
  have hlt : x < z := lt_of_le_of_ne hxz fun he => hx.ne (he.symm ▸ hz0)
  have hd' := hd z ⟨hxz, hzy⟩ hz0
  have hdf : DifferentiableAt ℝ f z := by
    by_contra hh
    exact hd'.ne (deriv_zero_of_not_differentiableAt hh)
  have hsl : ∀ᶠ t in 𝓝[<] z, slope f z t < 0 :=
    ((hasDerivAt_iff_tendsto_slope.mp hdf.hasDerivAt).mono_left
      (nhdsLT_le_nhdsNE z)).eventually (gt_mem_nhds hd')
  have ht : ∀ᶠ t in 𝓝[<] z, x < t ∧ t < z :=
    (show ∀ᶠ t in 𝓝[<] z, x < t from mem_nhdsWithin_of_mem_nhds (lt_mem_nhds hlt)).and
      self_mem_nhdsWithin
  obtain ⟨t, hst, hxt, htz⟩ := (hsl.and ht).exists
  rw [slope_def_field, hz0, sub_zero, div_lt_iff_of_neg (sub_neg.mpr htz), zero_mul] at hst
  obtain ⟨u, hu, hu0⟩ := intermediate_value_Icc hxt.le
    (hc.mono (Icc_subset_Icc_right (htz.le.trans hzy))) (show (0 : ℝ) ∈ _ from ⟨hx.le, hst.le⟩)
  exact not_le_of_gt (hu.2.trans_lt htz) (hz.2 ⟨⟨hu.1, hu.2.trans (htz.le.trans hzy)⟩, hu0⟩)

theorem neg_crossing_strict {f : ℝ → ℝ} {x y : ℝ} (hxy : x < y)
    (hc : ContinuousOn f (Icc x y)) (hx : f x ≤ 0)
    (hd : ∀ z ∈ Icc x y, f z = 0 → deriv f z < 0) : f y < 0 := by
  rcases hx.eq_or_lt with he | he
  · have hd' := hd x (left_mem_Icc.mpr hxy.le) he
    have hdf : DifferentiableAt ℝ f x := by
      by_contra hh
      exact hd'.ne (deriv_zero_of_not_differentiableAt hh)
    have hsl : ∀ᶠ t in 𝓝[>] x, slope f x t < 0 :=
      ((hasDerivAt_iff_tendsto_slope.mp hdf.hasDerivAt).mono_left
        (nhdsGT_le_nhdsNE x)).eventually (gt_mem_nhds hd')
    have ht : ∀ᶠ t in 𝓝[>] x, t < y ∧ x < t :=
      (show ∀ᶠ t in 𝓝[>] x, t < y from mem_nhdsWithin_of_mem_nhds (gt_mem_nhds hxy)).and
        self_mem_nhdsWithin
    obtain ⟨t, hst, hty, hxt⟩ := (hsl.and ht).exists
    rw [slope_def_field, he, sub_zero, div_lt_iff₀ (sub_pos.mpr hxt), zero_mul] at hst
    exact neg_crossing hty (hc.mono (Icc_subset_Icc_left hxt.le)) hst
      (fun z hz => hd z (Icc_subset_Icc_left hxt.le hz))
  exact neg_crossing hxy hc he hd


/-- The logarithmic threshold is strictly decreasing in the order. -/
theorem threshold_strictAnti {z : ℝ} (hz : 0 < z) :
    StrictAntiOn (fun t : ℝ => log (1 + t*z) / t) (Ioi 0) := by
  have hd (t : ℝ) (ht : 0 < t) :
      HasDerivAt (fun t : ℝ => log (1 + t*z) / t)
        ((z/(1+t*z)*t - log (1+t*z)) / t^2) t := by
    have he : HasDerivAt (fun y => 1+y*z) z t := by
      simpa using ((hasDerivAt_id' t).mul_const z).const_add 1
    simpa using (he.log (by positivity)).div (hasDerivAt_id' t) ht.ne'
  apply strictAntiOn_of_deriv_neg (convex_Ioi _)
    (fun t ht => (hd t ht).continuousAt.continuousWithinAt)
  rw [isOpen_Ioi.interior_eq]
  intro t ht
  change 0 < t at ht
  rw [(hd t ht).deriv]
  have hu : 1 < 1+t*z := lt_add_of_pos_right _ (mul_pos ht hz)
  have hl := log_lt_sub_one_of_pos (inv_pos.mpr (zero_lt_one.trans hu))
    (ne_of_lt (inv_lt_one_of_one_lt₀ hu))
  rw [log_inv] at hl
  have he : z/(1+t*z)*t = 1-(1+t*z)⁻¹ := by
    field_simp
    ring
  apply div_neg_of_neg_of_pos _ (sq_pos_of_pos ht)
  rw [he]
  linarith

end Selection
