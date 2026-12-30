import NonregularTest
import NonregularPrefix
import NonregularArea

/-! Nonregular part of the middle-multiplicity ≥ 2 exclusion, with the
endpoint geometry supplied by the actual Gaussian product score.
The profile, the crossing and its two slope controls remain inputs. -/
noncomputable section
open Set Real Selection
namespace Profiles

theorem nonregularScoreExclusion {n : ℕ} {w : Fin n → ℝ} (hw : Law w) (v : Fin n → ℝ)
    {a f : ℝ → ℝ} {β p q x y S Λ m b P : ℝ}
    (hb : 0 < β) (hb' : β ≤ 1/4) (hp : 0 < p) (hq : 0 < q)
    (hx : 0 < x) (hy : 0 < y) (hS : 0 < S) (hd : 1 < Λ*S) (hm : 2 ≤ m)
    (ha : 5 ≤ gaussianM w v (x+y))
    (ht : gaussianM w v (x+y) - (x+y) ≤ 5/4)
    (he : logGap (gaussianJ w v) (x+y) - logGap (gaussianJ w v) x = q)
    (hx' : β*x = Λ * (exp (β*p) - 1)) (hy' : β*y = Λ * (1 - exp (-(β*q))))
    (ha0 : a (-p) = 0) (ha1 : a 0 = x) (ha2 : a q = x+y)
    (hdiff : ∀ t ∈ Icc (-p) q, HasDerivAt a (f t * exp (-(β*t)) / S) t)
    (h0 : f 0 = 1) (hB : Λ*S ≤ f (-p))
    (hc : ContinuousOn f (Icc (-p) 0))
    (hf : p ≤ 0.57 → ConvexOn ℝ (Icc (-p) 0) f)
    (hb0 : 0 ≤ b) (hb1 : b ≤ q) (hP : 0 < P) (hfb : f b = Λ*S)
    (hl : ∀ t ∈ Icc 0 b, f t ≤ Λ*S ∧ ∃ z ≤ P, HasDerivAt f z t)
    (hr : ∀ t ∈ Icc b q, Λ*S ≤ f t ∧ ∃ z, P ≤ (1+11*q)*z ∧ HasDerivAt f z t) :
    (1+y/x)^2*(Λ*S-1)/m < exp ((1-β)*q) * (f q - Λ*S) +
      (y/x)^2 * exp (-((1-β)*p)) * (f (-p) - Λ*S) := by
  have hx0 : Icc (-p) 0 ⊆ Icc (-p) q := Icc_subset_Icc le_rfl hq.le
  have hy0 : Icc 0 q ⊆ Icc (-p) q := Icc_subset_Icc (neg_nonpos.mpr hp.le) le_rfl
  obtain ⟨hg,hs⟩ := nonreg_gaussian_gap hw v hx hy ha ht he
  have hpre := nonreg_prefix hb hp hq hx hy hS hd hx' hy' ha0 ha1
    (fun t hu => hdiff t (hx0 hu)) h0 hc hf
  have hpost := deficit257 (a := a) (Λ := Λ) hb0 hb1 hP hb hS
    (by simpa [ha1,ha2] using hy') (fun t hu => hdiff t (hy0 hu)) h0 hfb hl hr
  exact nonreg_defect hb hb' hp hq hx hy (sub_pos.mpr hd) hm hg hs hpost
    (sub_nonneg.mpr hB) hpre

end Profiles
