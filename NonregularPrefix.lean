import ChordStationary
import NonregularGeometry
import GaussianCurvature
/-! Recover the geometric inputs for the nonregular exclusion from
the Gaussian integral and a regular-prefix estimate for the profile. -/
noncomputable section
open Set Real Selection
namespace Profiles

theorem nonreg_prefix {a f : ℝ → ℝ} {β x y p q S Λ : ℝ}
    (hb : 0 < β) (hp : 0 < p) (hq : 0 < q) (hx : 0 < x) (hy : 0 < y)
    (hS : 0 < S) (hd : 1 < Λ*S)
    (hx' : β*x = Λ * (exp (β*p) - 1)) (hy' : β*y = Λ * (1 - exp (-(β*q))))
    (ha0 : a (-p) = 0) (ha1 : a 0 = x)
    (ha : ∀ t ∈ Icc (-p) 0, HasDerivAt a (f t * exp (-(β*t)) / S) t)
    (h0 : f 0 = 1) (hc : ContinuousOn f (Icc (-p) 0))
    (hf : p ≤ 0.57 → ConvexOn ℝ (Icc (-p) 0) f) :
    0.57*(y/x) ≤ q ∨
      (p ≤ 0.57 ∧ (Λ*S-1)/chordR (β*p) ≤ f (-p)-Λ*S) := by
  by_cases ht : p ≤ 0.57
  · right
    have he := chordMean_zero (a := a) (Λ := Λ) hb hS (neg_nonpos.mpr hp.le)
      hc ha (by simpa [ha0,ha1] using hx')
    have hh := weightedLeftDefect (d := Λ*S-1) hb hp h0 hc (hf ht) (by
      simpa only [show 1+(Λ*S-1) = Λ*S by ring] using he)
    exact ⟨ht,by simpa only [show 1+(Λ*S-1) = Λ*S by ring] using hh⟩
  left
  have hΛ : Λ ≠ 0 := by
    intro hz
    rw [hz,zero_mul] at hd
    linarith
  have hs : 1 - exp (-(β*q)) = y/x * (exp (β*p) - 1) := by
    apply mul_left_cancel₀ hΛ
    rw [← hy',mul_left_comm,← hx',mul_comm β x,← mul_assoc,div_mul_cancel₀ _ hx.ne',mul_comm β y]
  have hr := div_pos hy hx
  have hh := chordS_strict hb hp hr hs
  linarith [chordS_bound hb hq, mul_nonneg hb.le (sq_nonneg (chordS β q)),
    mul_lt_mul_of_pos_left (lt_of_not_ge ht) hr]

theorem nonreg_gaussian_gap {n : ℕ} {w : Fin n → ℝ} (hw : Law w) (v : Fin n → ℝ)
    {x y q : ℝ} (hx : 0 < x) (hy : 0 < y)
    (ha : 5 ≤ gaussianM w v (x+y))
    (ht : gaussianM w v (x+y) - (x+y) ≤ 5/4)
    (he : logGap (gaussianJ w v) (x+y) - logGap (gaussianJ w v) x = q) :
    3.75 ≤ x+y ∧ (q ≤ 10.5 → y ≤ 3 ∧ 5*y-y^2/2 ≤ q) :=
  ⟨by linarith, scoreGapSmall hx hy (gaussianLogGap_deriv hw v)
    (gaussianM_pos hw v) (gaussianM_difference hw v) ha he⟩

end Profiles
