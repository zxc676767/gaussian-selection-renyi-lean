import Clip10Moments
import Clip10Cross

noncomputable section
open Set Real MeasureTheory ProbabilityTheory Filter
open scoped Topology
namespace Selection

theorem clip10_poly_integral {g : ℝ → ℝ} (hg : Pg9 g) (b : ℝ) :
    (∫ t, clip10Poly b (g t) ∂gaussianReal 0 1) =
      2*(∫ t, (g t)^3 ∂gaussianReal 0 1)-3*b*(∫ t, (g t)^2 ∂gaussianReal 0 1) := by
  unfold clip10Poly
  rw [integral_sub ((clip10_int (hg.pow 3)).const_mul _) ((clip10_int (hg.pow 2)).const_mul _),
    integral_mul_left,integral_mul_left]

theorem clip10_compare {g : ℝ → ℝ} (hm : Monotone g) (hf : LipschitzWith 1 g)
    (a : ℝ) (he : (∫ t, (g t)^2 ∂gaussianReal 0 1) = clip10V a) :
    (∫ t, (g t)^3 ∂gaussianReal 0 1) ≤ clip10T a := by
  have hg := clip10_pg hf
  have hh := clip10_hpg a
  rw [← clip10_h3]
  by_cases ha : g a ≤ 0
  · apply integral_mono (clip10_int (hg.pow 3)) (clip10_int (hh.pow 3))
    intro t
    have h : g t ≤ clip10H a t := by
      rcases le_total t a with h|h
      · exact ((hm h).trans ha).trans (le_max_right _ _)
      exact le_trans (by linarith only [clip10_increment hf h,ha] : g t ≤ t-a) (le_max_left _ _)
    exact (Odd.strictMono_pow (by decide : Odd 3)).monotone h
  by_cases hd : ∃ d, a ≤ d ∧ g d ≤ d-a
  · obtain ⟨d,hd,hd'⟩ := hd
    have hc : Continuous (fun t => g t-(t-a)) :=
      hf.continuous.sub (continuous_id.sub continuous_const)
    obtain ⟨c,hc',hcz⟩ := intermediate_value_Icc' hd hc.continuousOn
      (show (0:ℝ) ∈ Icc (g d-(d-a)) (g a-(a-a)) from
        ⟨sub_nonpos.mpr hd',by linarith only [ha]⟩)
    have hi {f : ℝ → ℝ} (h : Pg9 f) :
        Integrable (fun t => clip10Poly (c-a) (f t)) (gaussianReal 0 1) :=
      ((clip10_int (h.pow 3)).const_mul _).sub' ((clip10_int (h.pow 2)).const_mul _)
    have h := integral_mono (hi hg) (hi hh) (clip10_touch hm hf hc'.1 (sub_eq_zero.mp hcz))
    rw [clip10_poly_integral hg,clip10_poly_integral hh,he,clip10_h2] at h
    linarith only [h]
  push_neg at hd
  have hs : ∀ t, (clip10H a t)^2 ≤ (g t)^2 := by
    intro t
    rcases le_total t a with ht|ht
    · rw [clip10H,max_eq_right (sub_nonpos.mpr ht)]
      simpa using sq_nonneg (g t)
    rw [clip10H,max_eq_left (sub_nonneg.mpr ht)]
    exact pow_le_pow_left₀ (sub_nonneg.mpr ht) (hd t ht).le 2
  have hq := (integral_eq_iff_of_ae_le (clip10_int (hh.pow 2)) (clip10_int (hg.pow 2))
    (Eventually.of_forall hs)).mp ((clip10_h2 a).trans he.symm)
  apply le_of_eq
  apply integral_congr_ae
  filter_upwards [hq] with t ht
  change (clip10H a t)^2 = (g t)^2 at ht
  rcases le_total t a with h|h
  · rw [clip10H,max_eq_right (sub_nonpos.mpr h)] at ht ⊢
    rw [show g t = 0 by nlinarith only [ht]]
  rw [clip10H,max_eq_left (sub_nonneg.mpr h)] at ht
  exact False.elim ((pow_lt_pow_left₀ (hd t h) (sub_nonneg.mpr h) (by decide : (2:ℕ) ≠ 0)).ne ht)

end Selection
