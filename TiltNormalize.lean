import TiltLine
import TiltIntegral

noncomputable section
open Real MeasureTheory Set
namespace Selection

theorem tilt_weight_mono {x : ℝ} (hx : 0 < x) :
    Monotone (fun t : ℝ => shiftedHazard x (t+x)) := by
  intro a b hab
  have he : StrictMono (shiftedHazard x) := by
    apply strictMono_of_deriv_pos
    intro t
    rw [(shiftedHazard_deriv x t).deriv]
    exact mul_pos (div_pos (gaussianOmega_pos _) (gaussianOmega_pos _))
      (sub_pos.mpr (millsL_strict (by linarith : t-x < t)))
  exact he.monotone (add_le_add_right hab x)

theorem tilt_weight_convex {x a b c : ℝ} (hx : 0 < x) (hab : a < b) (hbc : b < c) :
    (shiftedHazard x (b+x)-shiftedHazard x (a+x))*(millsL (c+x)-millsL (b+x)) ≤
    (shiftedHazard x (c+x)-shiftedHazard x (b+x))*(millsL (b+x)-millsL (a+x)) := by
  have ha := millsL_strict (show a+x < b+x by linarith)
  have hb := millsL_strict (show b+x < c+x by linarith)
  have hh := (millsW_convex hx).convexOn.slope_mono_adjacent
    (mem_Ioi.mpr (millsL_pos _)) (mem_Ioi.mpr (millsL_pos _)) ha hb
  rw [div_le_div_iff₀ (sub_pos.mpr ha) (sub_pos.mpr hb)] at hh
  simpa only [millsW,millsX_l] using hh

theorem tilt_compare {f g : ℝ → ℝ} {A B x : ℝ} (hx : 0 < x)
    (hA : 0 < A) (hB : 0 < B)
    (hi : ∀ a b c : ℝ, a < b → b < c → g a / B < f a / A → g c / B < f c / A →
      g b / B < f b / A)
    (hF : Integrable (tiltD f x)) (hG : Integrable (tiltD g x))
    (hFL : Integrable (fun t => tiltD f x t * millsL (t+x)))
    (hGL : Integrable (fun t => tiltD g x t * millsL (t+x)))
    (hFW : Integrable (tiltD f 0)) (hGW : Integrable (tiltD g 0))
    (he : (∫ t, tiltD f x t) = A) (he' : (∫ t, tiltD g x t) = B)
    (hm : (∫ t, tiltD f x t * millsL (t+x))/A < (∫ t, tiltD g x t * millsL (t+x))/B) :
    (∫ t, tiltD f 0 t)/A ≤ (∫ t, tiltD g 0 t)/B := by
  let F := fun t => tiltD f x t/A - tiltD g x t/B
  let L := fun t => millsL (t+x)
  let W := fun t => shiftedHazard x (t+x)
  have h0 : Integrable F := (hF.div_const A).sub (hG.div_const B)
  have hl : (fun t => F t * L t) =
      fun t => tiltD f x t * millsL (t+x)/A - tiltD g x t * millsL (t+x)/B := by
    ext t
    simp only [F,L,sub_mul,div_mul_eq_mul_div]
  have hw : (fun t => F t * W t) = fun t => tiltD f 0 t/A - tiltD g 0 t/B := by
    ext t
    simp only [F,W,tiltD,shiftedHazard,add_sub_cancel_right,add_zero]
    field_simp [(gaussianOmega_pos (t+x)).ne']
    ring
  have hl' : Integrable (fun t => F t * L t) := by
    rw [hl]
    exact (hFL.div_const A).sub (hGL.div_const B)
  have hw' : Integrable (fun t => F t * W t) := by
    rw [hw]
    exact (hFW.div_const A).sub (hGW.div_const B)
  have hpos (t : ℝ) : 0 < F t ↔ g t/B < f t/A := by
    rw [show F t = (f t/A-g t/B)*gaussianOmega (t+x) by
      simp only [F,tiltD,sub_mul,div_mul_eq_mul_div],mul_pos_iff_of_pos_right (gaussianOmega_pos _),
      sub_pos]
  have hz : (∫ t, F t) = 0 := by
    unfold F
    rw [integral_sub (hF.div_const A) (hG.div_const B), integral_div,integral_div,he,he',
      div_self hA.ne',div_self hB.ne',sub_self]
  have hneg : (∫ t, F t * L t) < 0 := by
    rw [hl,integral_sub (hFL.div_const A) (hGL.div_const B),integral_div,integral_div]
    exact sub_neg.mpr hm
  have ht := tilt_line h0 hl' hw' hz hneg
    (fun _ _ h => millsL_strict (add_lt_add_right h x)) (tilt_weight_mono hx)
    (fun a b c hab hbc ha hc => ((hpos b).mpr
      (hi a b c hab hbc ((hpos a).mp ha) ((hpos c).mp hc))).le)
    (fun _ _ _ hab hbc => tilt_weight_convex hx hab hbc)
  rw [hw,integral_sub (hFW.div_const A) (hGW.div_const B),integral_div,integral_div] at ht
  exact sub_nonpos.mp ht

end Selection
