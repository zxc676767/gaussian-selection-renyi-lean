import ChordIntegral
import Mathlib.Analysis.Calculus.Deriv.Inv
import Mathlib.Analysis.Convex.Deriv

/-! Derive convexity for the change of variables used at a regular
endpoint, from the differential estimate (differential3). -/
noncomputable section
open Set Real
namespace Profiles

def chordProfile (β S : ℝ) (N : ℝ → ℝ) (t : ℝ) := S * exp (β*t) / N t
def chordRate (β : ℝ) (N C : ℝ → ℝ) (t : ℝ) := β - C t / (N t)^2

theorem chordProfile_deriv {β S t : ℝ} {N C : ℝ → ℝ} (hn : 0 < N t)
    (hN : HasDerivAt N (C t / N t) t) :
    HasDerivAt (chordProfile β S N)
      (chordProfile β S N t * chordRate β N C t) t := by
  have h := ((hasDerivAt_id' t).const_mul β).exp.const_mul S
  unfold chordProfile chordRate
  convert h.div hN hn.ne' using 1
  field_simp
  ring

theorem chordRate_deriv {β t v : ℝ} {N C : ℝ → ℝ} (hn : 0 < N t)
    (hN : HasDerivAt N (C t / N t) t) (hC : HasDerivAt C (v / N t) t) :
    HasDerivAt (chordRate β N C)
      ((2*(C t)^2 - N t * v) / (N t)^4) t := by
  unfold chordRate
  convert (hC.div (hN.pow 2) (pow_ne_zero 2 hn.ne')).const_sub β using 1
  field_simp
  ring


/-- N(t)=M(a(t)), C(t)=k''(a(t)), with a'=1/N. The signs and
derivatives only have to hold on the interval of integration. -/
theorem chordProfile_convex {β S l u : ℝ} {N C : ℝ → ℝ} (hS : 0 < S)
    (hn : ∀ t ∈ Icc l u, 0 < N t)
    (hN : ∀ t ∈ Icc l u, HasDerivAt N (C t / N t) t)
    (hC : ∀ t ∈ Icc l u, ∃ v, HasDerivAt C (v / N t) t ∧ N t * v ≤ 2*(C t)^2) :
    ConvexOn ℝ (Icc l u) (chordProfile β S N) := by
  let f := chordProfile β S N
  let g := chordRate β N C
  have hf (t) (ht : t ∈ Icc l u) : HasDerivAt f (f t * g t) t :=
    chordProfile_deriv (hn t ht) (hN t ht)
  have hu (t) (ht : t ∈ Icc l u) : ∃ d : ℝ,
      HasDerivAt (fun s => f s * g s) d t ∧ 0 ≤ d := by
    obtain ⟨v, hv, hv'⟩ := hC t ht
    refine ⟨_, (hf t ht).mul (chordRate_deriv (β := β) (hn t ht) (hN t ht) hv), ?_⟩
    have hpos : 0 < f t := div_pos (mul_pos hS (exp_pos _)) (hn t ht)
    exact add_nonneg (by rw [mul_assoc, ← sq]; exact mul_nonneg hpos.le (sq_nonneg _))
      (mul_nonneg hpos.le (div_nonneg (sub_nonneg.mpr hv') (by positivity)))
  have hmono : MonotoneOn (fun s => f s * g s) (Icc l u) := by
    apply monotoneOn_of_deriv_nonneg (convex_Icc _ _)
    · intro t ht
      obtain ⟨_, hd, _⟩ := hu t ht
      exact hd.continuousAt.continuousWithinAt
    · intro t ht
      obtain ⟨_, hd, _⟩ := hu t (interior_subset ht)
      exact hd.differentiableAt.differentiableWithinAt
    · intro t ht
      obtain ⟨_, hd, hle⟩ := hu t (interior_subset ht)
      rw [hd.deriv]
      exact hle
  apply MonotoneOn.convexOn_of_deriv (convex_Icc _ _)
  · exact fun t ht => (hf t ht).continuousAt.continuousWithinAt
  · exact fun t ht => (hf t (interior_subset ht)).differentiableAt.differentiableWithinAt
  intro x hx y hy hxy
  have hx' : x ∈ Icc l u := interior_subset hx
  have hy' : y ∈ Icc l u := interior_subset hy
  change deriv f x ≤ deriv f y
  rw [(hf x hx').deriv, (hf y hy').deriv]
  exact hmono hx' hy' hxy

end Profiles
