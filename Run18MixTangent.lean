import Run18MixScale
import Clip10Diff

/-! Exact minimum of the normal excess-loss functional. -/
noncomputable section
open MeasureTheory ProbabilityTheory Set Real
namespace Selection

theorem mix18_tangent (v z : ℝ) :
    bin18G (gaussianPhi v) ≤ gaussianPhi v*z + clip10U z ∧
      (bin18G (gaussianPhi v) = gaussianPhi v*z + clip10U z ↔ z = -v) := by
  let f := fun x => gaussianPhi v*x + clip10U x
  have he : bin18G (gaussianPhi v) = f (-v) := by
    dsimp only [f]
    rw [bin18_profile,clip10U,neg_neg,triad_pdf_even]
    ring
  have hd (x : ℝ) : HasDerivAt f (gaussianPhi v - gaussianPhi (-x)) x := by
    simpa only [mul_one,sub_eq_add_neg] using
      ((hasDerivAt_id' x).const_mul (gaussianPhi v)).add (clip10_ud x)
  have hc : Continuous f := continuous_iff_continuousAt.mpr fun x => (hd x).continuousAt
  have ht {x y : ℝ} (h : x < y) : ∃ c ∈ Ioo x y,
      (gaussianPhi v - gaussianPhi (-c))*(y-x) = f y - f x := by
    obtain ⟨c,hh,hy⟩ := exists_hasDerivAt_eq_slope f _ h hc.continuousOn (fun t _ => hd t)
    exact ⟨c,hh,(eq_div_iff (sub_pos.mpr h).ne').mp hy⟩
  change _ ≤ f z ∧ (_ = f z ↔ _)
  rw [he]
  rcases lt_trichotomy z (-v) with h|h|h
  · obtain ⟨c,hh,hy⟩ := ht h
    have h1 := sub_neg.mpr (gaussianPhi_strict (show v < -c by linarith only [hh.2]))
    have h2 := sub_neg.mp (hy.symm.trans_lt (mul_neg_of_neg_of_pos h1 (sub_pos.mpr h)))
    exact ⟨h2.le,iff_of_false h2.ne h.ne⟩
  · rw [h];simp
  obtain ⟨c,hh,hy⟩ := ht h
  have h1 := sub_pos.mpr (gaussianPhi_strict (show -c < v by linarith only [hh.1]))
  have h2 := sub_pos.mp ((mul_pos h1 (sub_pos.mpr h)).trans_eq hy)
  exact ⟨h2.le,iff_of_false h2.ne h.ne'⟩

theorem mix18_minor {b : ℝ} (hb : b ∈ Ioo (0:ℝ) 1) (t : ℝ) :
    √2 * bin18G b ≤ b*t + ∫ v, max (v.1-v.2-t) 0
      ∂(gaussianReal 0 1).prod (gaussianReal 0 1) := by
  obtain ⟨v,rfl⟩ := bin18_inverse hb
  let z := t/√2
  have he : t = √2*z := (mul_div_cancel₀ t (by positivity : (√2:ℝ) ≠ 0)).symm
  rw [he,mix18_value]
  exact (mul_le_mul_of_nonneg_left (mix18_tangent v z).1 (Real.sqrt_nonneg 2)).trans_eq
    (by ring)

end Selection
