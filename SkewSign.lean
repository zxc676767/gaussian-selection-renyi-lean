import SkewCases
import SkewCross
import SkewRatio
import SkewReflect

/-! The four sign conclusions for the third central moment of a smooth density. -/
noncomputable section
open MeasureTheory Real Set
namespace Selection

variable {f V : ℝ → ℝ} {m : ℝ}

theorem skew_order {g D : ℝ → ℝ}
    (hg : StrictConcaveOn ℝ (Ici (0:ℝ)) g) (h0 : g 0 = 0)
    (hle : ∀ t, 0 ≤ D t → 0 ≤ g t) (hlt : ∀ t, 0 < g t → 0 < D t)
    (x y : ℝ) (hx : 0 < x) (hxy : x < y) (hy : 0 ≤ D y) : 0 < D x := by
  apply hlt
  have hp := lt_of_le_of_lt (mul_nonneg hx.le (hle y hy)) (skew_slope hg h0 hx hxy)
  exact pos_of_mul_pos_right hp (hx.trans hxy).le

theorem SkewLaw.sign_left (h : SkewLaw f V m)
    (hs : ∀ z : ℝ, 0 < z → deriv (deriv V) (m-z) < deriv (deriv V) (m+z)) :
    (∫ x, (x-m)^3*f x) < 0 := by
  obtain ⟨hi,hz⟩ := h.centered (skew_first_integrable h.int h.moment)
  obtain ⟨h₁,he⟩ := skew_reflect 1 ⟨0,rfl⟩ hi
  obtain ⟨h₃,he'⟩ := skew_reflect 3 ⟨1,rfl⟩ (skew_cube_integrable h.int h.moment m)
  rw [← he']
  refine skew_cross (D := fun z => f (m+z) - f (m-z)) ?_ h₁ h₃ (he.trans hz) ?_
  · exact (h.cont.comp (continuous_const.add continuous_id)).sub
      (h.cont.comp (continuous_const.sub continuous_id))
  have hc := skew_ratio h.potential h.second hs
  obtain ⟨C,hC,hf⟩ := h.density
  apply skew_order hc (by simp)
  · intro t ht
    simp only [hf, sub_nonneg, mul_le_mul_iff_of_pos_left hC, exp_le_exp, neg_le_neg_iff] at ht
    exact sub_nonneg.mpr ht
  intro t ht
  simp only [hf, sub_pos, mul_lt_mul_iff_of_pos_left hC, exp_lt_exp, neg_lt_neg_iff]
  exact sub_pos.mp ht

theorem SkewLaw.sign_right (h : SkewLaw f V m)
    (hs : ∀ z : ℝ, 0 < z → deriv (deriv V) (m+z) < deriv (deriv V) (m-z)) :
    0 < ∫ x, (x-m)^3*f x := by
  obtain ⟨hi,hz⟩ := h.centered (skew_first_integrable h.int h.moment)
  obtain ⟨h₁,he⟩ := skew_reflect 1 ⟨0,rfl⟩ hi
  obtain ⟨h₃,he'⟩ := skew_reflect 3 ⟨1,rfl⟩ (skew_cube_integrable h.int h.moment m)
  let D := fun z => -(f (m+z) - f (m-z))
  have hc : Continuous D := ((h.cont.comp (continuous_const.add continuous_id)).sub
    (h.cont.comp (continuous_const.sub continuous_id))).neg
  have hh : (∫ z in Ioi (0:ℝ), z^3*D z) < 0 := by
    apply skew_cross hc
    · simpa only [D, mul_neg] using h₁.neg
    · simpa only [D, mul_neg] using h₃.neg
    · simp only [D, mul_neg, integral_neg, he, hz, neg_zero]
    have hd : deriv (fun x => -V x) = fun x => -deriv V x :=
      funext fun x => (h.potential x).hasDerivAt.neg.deriv
    have hdd : Differentiable ℝ (deriv (fun x => -V x)) := by
      rw [hd]
      exact h.second.neg
    have hg := skew_ratio (V := fun x => -V x) (m := m) h.potential.neg hdd (by
      intro z hz'
      rw [hd, (h.second (m-z)).hasDerivAt.neg.deriv, (h.second (m+z)).hasDerivAt.neg.deriv]
      exact neg_lt_neg (hs z hz'))
    obtain ⟨C,hC,hf⟩ := h.density
    apply skew_order hg (by simp)
    · intro t ht
      simp only [D, hf, neg_sub, sub_nonneg, mul_le_mul_iff_of_pos_left hC, exp_le_exp] at ht
      exact sub_nonneg.mpr ht
    intro t ht
    simp only [D, hf, neg_sub, sub_pos, mul_lt_mul_iff_of_pos_left hC, exp_lt_exp]
    exact sub_pos.mp ht
  simpa only [D, mul_neg, integral_neg, he', neg_lt_zero] using hh


/-- Global monotonicity or even curvature with strictly monotone right half.
The second route uses continuity only for the comparison at zero. -/
theorem lemma9 (h : SkewLaw f V m) :
    let G := deriv (deriv V)
    let T := ∫ x, (x-m)^3 * f x
    (StrictMono G → T < 0) ∧ (StrictAnti G → 0 < T) ∧
      (0 < m → Continuous G → (∀ x, G (-x) = G x) →
        (StrictMonoOn G (Ioi 0) → T < 0) ∧ (StrictAntiOn G (Ioi 0) → 0 < T)) := by
  dsimp only
  refine ⟨fun hi => h.sign_left fun z hz => hi (by linarith),
    fun hi => h.sign_right fun z hz => hi (by linarith), ?_⟩
  intro hm hc he
  exact ⟨fun hi => h.sign_left (skew_even_compare hc he hi hm),
    fun hi => h.sign_right (skew_even_compare_rev hc he hi hm)⟩

end Selection
