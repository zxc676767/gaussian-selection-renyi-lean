import ChordRatio
import Mathlib.MeasureTheory.Integral.FundThmCalculus
import Mathlib.Analysis.Convex.Function

/-! The endpoint bounds in the regular case of Theorem 180. Convexity
and the two mean identities suffice, via an exact weighted integral. -/
noncomputable section
open Set Real MeasureTheory
namespace Profiles

def chordPrimitive (β a b A B t : ℝ) : ℝ :=
  (β * ((t - b) * A + (a - t) * B) + (A - B)) * exp (-(β*t))

def chordWeight (β a b A B t : ℝ) : ℝ :=
  β^2 * ((b - t) * A + (t - a) * B) * exp (-(β*t))

theorem chordPrimitive_deriv (β a b A B t : ℝ) :
    HasDerivAt (chordPrimitive β a b A B) (chordWeight β a b A B t) t := by
  have h := hasDerivAt_id' t
  have u := ((h.sub_const b).mul_const A).add ((h.const_sub a).mul_const B)
  unfold chordPrimitive chordWeight
  convert ((u.const_mul β).add_const (A-B)).mul (h.const_mul β).neg.exp using 1
  ring

theorem chordPrimitive_diff (β a b A B : ℝ) :
    chordPrimitive β a b A B b - chordPrimitive β a b A B a =
    exp (-(β*a)) *
      (A * (β*(b-a) - 1 + exp (-(β*(b-a)))) +
       B * (1 - (1 + β*(b-a)) * exp (-(β*(b-a))))) := by
  have he : exp (-(β*b)) = exp (-(β*a)) * exp (-(β*(b-a))) := by
    rw [← exp_add]
    congr 1
    ring
  unfold chordPrimitive
  rw [he]
  ring


theorem convexWeightedChord {f : ℝ → ℝ} {a b : ℝ} (hab : a < b)
    (hf : ConvexOn ℝ (Icc a b) f) (D β : ℝ) {t : ℝ} (ht : t ∈ Icc a b) :
    β^2 * (b-a) * ((f t - D) * exp (-(β*t))) ≤
      chordWeight β a b (f a - D) (f b - D) t := by
  have hp := sub_pos.mpr hab
  have hl : 0 ≤ (b-t)/(b-a) := div_nonneg (sub_nonneg.mpr ht.2) hp.le
  have hr : 0 ≤ (t-a)/(b-a) := div_nonneg (sub_nonneg.mpr ht.1) hp.le
  have hsum : (b-t)/(b-a) + (t-a)/(b-a) = 1 := by
    rw [← add_div, sub_add_sub_cancel, div_self hp.ne']
  have hlin := hf.2 (left_mem_Icc.mpr hab.le) (right_mem_Icc.mpr hab.le) hl hr hsum
  simp only [smul_eq_mul] at hlin
  have heq : (b-t)/(b-a)*a + (t-a)/(b-a)*b = t := by field_simp; ring
  rw [heq, div_mul_eq_mul_div, div_mul_eq_mul_div, ← add_div, le_div_iff₀ hp] at hlin
  have h : (b-a) * (f t - D) ≤ (b - t) * (f a - D) + (t - a) * (f b - D) := by
    linarith
  unfold chordWeight
  rw [← mul_assoc, mul_assoc (β^2) (b-a)]
  exact mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left h (sq_nonneg β))
    (exp_pos _).le


/-- A vanishing weighted mean of f - D gives an endpoint inequality
with explicit coefficients. Both the sign and the normalization of
the exponential density are handled in the computation. -/
theorem weightedChordEndpoints {f : ℝ → ℝ} {a b β D : ℝ} (hab : a < b)
    (hc : ContinuousOn f (Icc a b)) (hf : ConvexOn ℝ (Icc a b) f)
    (hm : (∫ t in a..b, (f t - D) * exp (-(β*t))) = 0) :
    0 ≤ (f a - D) * (β*(b-a) - 1 + exp (-(β*(b-a)))) +
        (f b - D) * (1 - (1 + β*(b-a)) * exp (-(β*(b-a)))) := by
  have he : Continuous (fun t : ℝ => exp (-(β*t))) :=
    continuous_exp.comp (continuous_const.mul continuous_id).neg
  have hi : IntervalIntegrable (fun t => β^2 * (b-a) * ((f t - D) * exp (-(β*t))))
      volume a b := by
    apply ContinuousOn.intervalIntegrable
    rw [uIcc_of_le hab.le]
    exact continuousOn_const.mul ((hc.sub continuousOn_const).mul he.continuousOn)
  have hj : IntervalIntegrable (chordWeight β a b (f a - D) (f b - D)) volume a b := by
    apply Continuous.intervalIntegrable
    unfold chordWeight
    exact (continuous_const.mul
      (((continuous_const.sub continuous_id).mul continuous_const).add
       ((continuous_id.sub continuous_const).mul continuous_const))).mul he
  have h := intervalIntegral.integral_mono_on hab.le hi hj
    (fun _ ht => convexWeightedChord hab hf D β ht)
  rw [intervalIntegral.integral_const_mul, hm, mul_zero,
    intervalIntegral.integral_eq_sub_of_hasDerivAt (fun t _ =>
      chordPrimitive_deriv β a b (f a - D) (f b - D) t) hj,
    chordPrimitive_diff] at h
  exact nonneg_of_mul_nonneg_right h (exp_pos _)


theorem weightedRightDefect {f : ℝ → ℝ} {β d q : ℝ}
    (hb : 0 < β) (hq : 0 < q) (h0 : f 0 = 1)
    (hc : ContinuousOn f (Icc 0 q)) (hf : ConvexOn ℝ (Icc 0 q) f)
    (hm : (∫ t in (0 : ℝ)..q, (f t - (1 + d)) * exp (-(β*t))) = 0) :
    d * chordR (β*q) ≤ f q - (1 + d) := by
  have h := weightedChordEndpoints hq hc hf hm
  rw [h0, sub_zero] at h
  rw [chordR, ← mul_div_assoc, div_le_iff₀ (chordR_den_pos (mul_pos hb hq))]
  linarith

theorem weightedLeftDefect {f : ℝ → ℝ} {β d p : ℝ}
    (hb : 0 < β) (hp : 0 < p) (h0 : f 0 = 1)
    (hc : ContinuousOn f (Icc (-p) 0)) (hf : ConvexOn ℝ (Icc (-p) 0) f)
    (hm : (∫ t in (-p)..0, (f t - (1 + d)) * exp (-(β*t))) = 0) :
    d / chordR (β*p) ≤ f (-p) - (1 + d) := by
  have h := weightedChordEndpoints (neg_neg_of_pos hp) hc hf hm
  rw [h0, zero_sub, neg_neg] at h
  rw [chordR, div_div_eq_mul_div, div_le_iff₀ (chordR_num_pos (mul_pos hb hp))]
  linarith


/-- The convex weighted-mean problem at a regular point violates the
necessary inequality (defects181) whenever the middle multiplicity is
at least two. The endpoint estimates are conclusions, not premises. -/
theorem regularChordExclusion {f : ℝ → ℝ} {β p q r d m : ℝ}
    (hb : 0 < β) (hb' : β ≤ 1) (hp : 0 < p) (hq : 0 < q) (hr : 0 < r)
    (hs : 1 - exp (-(β*q)) = r * (exp (β*p) - 1)) (hd : 0 < d) (hm : 2 ≤ m)
    (h0 : f 0 = 1) (hc : ContinuousOn f (Icc (-p) q)) (hf : ConvexOn ℝ (Icc (-p) q) f)
    (hl : (∫ t in (-p)..0, (f t - (1+d)) * exp (-(β*t))) = 0)
    (hu : (∫ t in (0 : ℝ)..q, (f t - (1+d)) * exp (-(β*t))) = 0) :
    (1+r)^2*d/m < exp ((1-β)*q) * (f q - (1+d)) +
      r^2 * exp (-((1-β)*p)) * (f (-p) - (1+d)) := by
  have h1 : Icc (-p) 0 ⊆ Icc (-p) q := Icc_subset_Icc le_rfl hq.le
  have h2 : Icc 0 q ⊆ Icc (-p) q := Icc_subset_Icc (neg_nonpos.mpr hp.le) le_rfl
  have hL := weightedLeftDefect hb hp h0 (hc.mono h1) (hf.subset h1 (convex_Icc _ _)) hl
  have hR := weightedRightDefect hb hq h0 (hc.mono h2) (hf.subset h2 (convex_Icc _ _)) hu
  apply lt_of_lt_of_le (chord257_exclusion hb hb' hp hq hr hs hd hm)
  apply add_le_add
  · unfold chordF
    rw [mul_left_comm]
    exact mul_le_mul_of_nonneg_left hR (exp_pos _).le
  · have he : d * (1 / chordF β p) = exp (-((1-β)*p)) * (d / chordR (β*p)) := by
      rw [chordF, exp_neg, div_eq_mul_inv, div_eq_mul_inv, mul_inv]
      ring
    rw [he, ← mul_assoc]
    exact mul_le_mul_of_nonneg_left hL (by positivity)

end Profiles
