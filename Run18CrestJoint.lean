import Run18CrestMean
import Mathlib.Analysis.Convex.SpecificFunctions.Basic

/-! Joint strict convexity of the root equation. -/
noncomputable section
open Real Set Filter
open scoped Topology
namespace Selection

def crest18I (d u : ℝ) := exp ((d+u)/2) - (1+u+√d*√u)

variable {a b d e u v : ℝ}

theorem crest18_joint (ha : 0 < a) (hb : 0 < b) (hs : a+b = 1)
    (hd : 0 ≤ d) (he : 0 ≤ e) (hu : 0 ≤ u) (hv : 0 ≤ v) (hne : d ≠ e ∨ u ≠ v) :
    crest18I (a*d+b*e) (a*u+b*v) < a*crest18I d u+b*crest18I e v := by
  unfold crest18I
  rw [show (a*d+b*e+(a*u+b*v))/2 = a*((d+u)/2)+b*((e+v)/2) by ring]
  by_cases h : d+u = e+v
  · have h' : d ≠ e := by
      intro h₀
      exact (hne.resolve_left (not_not.mpr h₀)) (by linarith only [h₀,h])
    have hm := crest18_strict ha hb hd he hu hv h h'
    have hx := convexOn_exp.2 (mem_univ ((d+u)/2)) (mem_univ ((e+v)/2)) ha.le hb.le hs
    simp only [smul_eq_mul] at hx
    linarith only [hm,hx,hs]
  have h' : (d+u)/2 ≠ (e+v)/2 := by exact fun h₀ => h (by linarith only [h₀])
  have hx := strictConvexOn_exp.2 (mem_univ ((d+u)/2)) (mem_univ ((e+v)/2)) h' ha hb hs
  simp only [smul_eq_mul] at hx
  linarith only [crest18_mean ha hb hd he hu hv,hx,hs]

theorem crest18_continuous (d : ℝ) : Continuous (crest18I d) := by
  unfold crest18I
  fun_prop

end Selection
