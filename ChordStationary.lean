import ChordIntegral

/-! Recover the integral identities used in Theorem 180 from the
stationary secants and the derivative of the inverse parametrization. -/
noncomputable section
open Set Real MeasureTheory
namespace Profiles

def chordMeanPrimitive (a : ℝ → ℝ) (β S Λ t : ℝ) : ℝ :=
  β * S * a t + Λ * S * exp (-(β*t))

theorem chordMean_derivative {a f : ℝ → ℝ} {β S Λ t : ℝ} (hS : 0 < S)
    (ha : HasDerivAt a (f t * exp (-(β*t)) / S) t) :
    HasDerivAt (chordMeanPrimitive a β S Λ)
      (β * ((f t - Λ*S) * exp (-(β*t)))) t := by
  have he := ((hasDerivAt_id' t).const_mul β).neg.exp
  unfold chordMeanPrimitive
  convert (ha.const_mul (β*S)).add (he.const_mul (Λ*S)) using 1
  field_simp
  ring

theorem chordMean_zero {a f : ℝ → ℝ} {β S Λ l u : ℝ} (hβ : 0 < β) (hS : 0 < S)
    (hlu : l ≤ u) (hc : ContinuousOn f (Icc l u))
    (ha : ∀ t ∈ Icc l u, HasDerivAt a (f t * exp (-(β*t)) / S) t)
    (he : β * (a u - a l) = Λ * (exp (-(β*l)) - exp (-(β*u)))) :
    (∫ t in l..u, (f t - Λ*S) * exp (-(β*t))) = 0 := by
  have hi : IntervalIntegrable (fun t => β * ((f t - Λ*S) * exp (-(β*t))))
      volume l u := by
    apply ContinuousOn.intervalIntegrable
    rw [uIcc_of_le hlu]
    have he' : Continuous (fun t : ℝ => exp (-(β*t))) :=
      continuous_exp.comp (continuous_const.mul continuous_id).neg
    exact continuousOn_const.mul ((hc.sub continuousOn_const).mul he'.continuousOn)
  have h := intervalIntegral.integral_eq_sub_of_hasDerivAt
    (f := chordMeanPrimitive a β S Λ) (fun t ht =>
      chordMean_derivative hS (ha t ((uIcc_of_le hlu) ▸ ht))) hi
  rw [intervalIntegral.integral_const_mul] at h
  apply mul_left_cancel₀ hβ.ne'
  rw [h, mul_zero]
  unfold chordMeanPrimitive
  have he' := congrArg (fun x => x * S) he
  dsimp only at he'
  linarith


/-- The weighted integral identities and the exponential length relation
are derived, rather than assumed. In the original notation, r = y/x,
t = k(a)-p, and β x = Λ(exp(βp)-1), β y = Λ(1-exp(-βq)). -/
theorem stationaryChordExclusion {a f : ℝ → ℝ} {β p q x y S Λ m : ℝ}
    (hb : 0 < β) (hb' : β ≤ 1) (hp : 0 < p) (hq : 0 < q) (hx : 0 < x) (hy : 0 < y)
    (hS : 0 < S) (hd : 1 < Λ * S) (hm : 2 ≤ m)
    (hx' : β*x = Λ * (exp (β*p) - 1)) (hy' : β*y = Λ * (1 - exp (-(β*q))))
    (ha0 : a (-p) = 0) (ha1 : a 0 = x) (ha2 : a q = x + y)
    (ha : ∀ t ∈ Icc (-p) q, HasDerivAt a (f t * exp (-(β*t)) / S) t)
    (h0 : f 0 = 1) (hc : ContinuousOn f (Icc (-p) q)) (hf : ConvexOn ℝ (Icc (-p) q) f) :
    (1+y/x)^2*(Λ*S-1)/m < exp ((1-β)*q) * (f q - Λ*S) +
      (y/x)^2 * exp (-((1-β)*p)) * (f (-p) - Λ*S) := by
  have h1 : Icc (-p) 0 ⊆ Icc (-p) q := Icc_subset_Icc le_rfl hq.le
  have h2 : Icc 0 q ⊆ Icc (-p) q := Icc_subset_Icc (neg_nonpos.mpr hp.le) le_rfl
  have hL := chordMean_zero (a := a) (Λ := Λ) hb hS (neg_nonpos.mpr hp.le)
    (hc.mono h1) (fun t ht => ha t (h1 ht)) (by simpa [ha0, ha1] using hx')
  have hR := chordMean_zero (a := a) (Λ := Λ) hb hS hq.le
    (hc.mono h2) (fun t ht => ha t (h2 ht)) (by simpa [ha1, ha2] using hy')
  have hΛ : Λ ≠ 0 := by
    intro he
    rw [he, zero_mul] at hd
    exact (not_lt_of_ge zero_le_one) hd
  have hs : 1 - exp (-(β*q)) = y/x * (exp (β*p) - 1) := by
    apply mul_left_cancel₀ hΛ
    rw [← hy', mul_left_comm, ← hx', mul_comm β x, ← mul_assoc, div_mul_cancel₀ _ hx.ne',
      mul_comm β y]
  have e : 1 + (Λ*S-1) = Λ*S := by ring
  have h := regularChordExclusion hb hb' hp hq (div_pos hy hx) hs (sub_pos.mpr hd) hm
    h0 hc hf (by simpa only [e] using hL) (by simpa only [e] using hR)
  simpa only [e] using h

end Profiles
