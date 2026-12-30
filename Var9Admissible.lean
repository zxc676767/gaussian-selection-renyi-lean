import Var9Improve
import Mathlib.Analysis.Convex.SpecificFunctions.Basic

/-! Feasibility in the logarithmic coordinate, conditional on a removable
convex part. Adding log(1+sH) corresponds to the linear reverse tilt. -/
noncomputable section
open Real Set MeasureTheory
namespace Selection

theorem var9_lift {u v a b s c : ℝ} (ha : 0 ≤ a) (hb : 0 ≤ b)
    (hs : 0 ≤ s) (hc : s ≤ c) (h : u ≤ v) (he : u+c*a ≤ v+c*b) :
    u+log (1+s*a) ≤ v+log (1+s*b) := by
  have hp : 0 < 1+s*a := by positivity
  have hq : 0 < 1+s*b := by positivity
  have hu : s*(a-b) ≤ v-u := by
    rcases le_total a b with h'|h'
    · exact (mul_nonpos_of_nonneg_of_nonpos hs (sub_nonpos.mpr h')).trans (sub_nonneg.mpr h)
    exact (mul_le_mul_of_nonneg_right hc (sub_nonneg.mpr h')).trans (by linarith only [he])
  have hi : (1+s*a)/(1+s*b) ≤ 1+(v-u) := by
    rw [div_le_iff₀ hq]
    linarith only [hu,mul_nonneg (sub_nonneg.mpr h) (mul_nonneg hs hb)]
  have hl := log_le_sub_one_of_pos (div_pos hp hq)
  rw [log_div hp.ne' hq.ne'] at hl
  linarith only [hl,hi]

theorem var9_feasible {S : Set ℝ} {f H : ℝ → ℝ} {s c : ℝ} (hs : 0 ≤ s) (hc : s ≤ c)
    (hh : ∀ z ∈ S, 0 ≤ H z)
    (hf : ConcaveOn ℝ S f) (hm : MonotoneOn f S)
    (hg : ConcaveOn ℝ S (fun z => f z+c*H z)) (hn : MonotoneOn (fun z => f z+c*H z) S) :
    ConcaveOn ℝ S (fun z => f z+log (1+s*H z)) ∧
    MonotoneOn (fun z => f z+log (1+s*H z)) S := by
  refine ⟨⟨hf.1,?_⟩,fun x hx y hy hxy =>
    var9_lift (hh x hx) (hh y hy) hs hc (hm hx hy hxy) (hn hx hy hxy)⟩
  intro x hx y hy a b ha hb hab
  have he := hf.2 hx hy ha hb hab
  have ht := hg.2 hx hy ha hb hab
  have hp := hh _ (hf.1 hx hy ha hb hab)
  have hq := hh x hx
  have hr := hh y hy
  have hl := strictConcaveOn_log_Ioi.concaveOn.2
    (show 1+s*H x ∈ Ioi (0:ℝ) from show 0 < 1+s*H x by positivity)
    (show 1+s*H y ∈ Ioi (0:ℝ) from show 0 < 1+s*H y by positivity) ha hb hab
  simp only [smul_eq_mul] at he ht hp hl ⊢
  have h := var9_lift (a := a*H x+b*H y) (by positivity) hp hs hc he (by linarith only [ht])
  rw [show a*(1+s*H x)+b*(1+s*H y) = 1+s*(a*H x+b*H y) by linarith only [hab]] at hl
  linarith only [h,hl]

end Selection
