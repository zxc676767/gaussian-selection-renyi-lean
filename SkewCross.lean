import Mathlib.MeasureTheory.Integral.SetIntegral
import Mathlib.MeasureTheory.Measure.Lebesgue.Basic
import Mathlib.Analysis.Convex.Deriv
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

/-! The crossing argument for the sign of the third moment. -/
noncomputable section
open MeasureTheory Set Filter
namespace Selection

theorem skew_ioi_pos {f : ℝ → ℝ} (hf : IntegrableOn f (Ioi (0 : ℝ)))
    (hp : ∀ᵐ z ∂volume.restrict (Ioi (0 : ℝ)), 0 < f z) :
    0 < ∫ z in Ioi (0 : ℝ), f z := by
  haveI : (ae (volume.restrict (Ioi (0 : ℝ)))).NeBot := by
    rw [ae_restrict_neBot, Real.volume_Ioi]
    exact ENNReal.top_ne_zero
  have hn : 0 ≤ᵐ[volume.restrict (Ioi (0 : ℝ))] f := hp.mono fun _ h => h.le
  apply lt_of_le_of_ne (integral_nonneg_of_ae hn)
  intro he
  have hz := (integral_eq_zero_iff_of_nonneg_ae hn hf).mp he.symm
  obtain ⟨z, hpos, hzero⟩ := (hp.and hz).exists
  exact hpos.ne' hzero

theorem skew_crossing_point {D : ℝ → ℝ} (hd : Continuous D)
    (h₁ : IntegrableOn (fun z => z^1*D z) (Set.Ioi (0:ℝ)))
    (hz : (∫ z in Set.Ioi (0:ℝ), z^1*D z) = 0)
    (h : ∀ x y : ℝ, 0 < x → x < y → 0 ≤ D y → 0 < D x) :
    ∃ c : ℝ, 0 < c ∧ D c = 0 := by
  have hn : ∃ y : ℝ, 0 < y ∧ D y ≤ 0 := by
    by_contra! hno
    apply (skew_ioi_pos h₁ _).ne' hz
    filter_upwards [ae_restrict_mem measurableSet_Ioi] with z hz'
    exact mul_pos (pow_pos hz' _) (hno z hz')
  have hp : ∃ x : ℝ, 0 < x ∧ 0 ≤ D x := by
    by_contra! hno
    have hp' : 0 < ∫ z in Ioi (0:ℝ), -(z^1*D z) := by
      apply skew_ioi_pos h₁.neg
      filter_upwards [ae_restrict_mem measurableSet_Ioi] with z hz'
      exact neg_pos.mpr (mul_neg_of_pos_of_neg (pow_pos hz' _) (hno z hz'))
    rw [integral_neg, hz, neg_zero] at hp'
    exact (lt_irrefl _) hp'
  obtain ⟨x, hx, hx'⟩ := hp
  obtain ⟨y, hy, hy'⟩ := hn
  have hxy : x ≤ y := le_of_not_gt fun hgt => (not_lt.mpr hy') (h y x hy hgt hx')
  obtain ⟨c, hc, he⟩ := intermediate_value_Icc' hxy hd.continuousOn
    (show (0 : ℝ) ∈ Icc (D y) (D x) from ⟨hy', hx'⟩)
  exact ⟨c, hx.trans_le hc.1, he⟩

theorem skew_cross {D : ℝ → ℝ} (hd : Continuous D)
    (h₁ : IntegrableOn (fun z => z^1*D z) (Set.Ioi (0:ℝ)))
    (h₃ : IntegrableOn (fun z => z^3*D z) (Set.Ioi (0:ℝ)))
    (hz : (∫ z in Set.Ioi (0:ℝ), z^1*D z) = 0)
    (h : ∀ x y : ℝ, 0 < x → x < y → 0 ≤ D y → 0 < D x) :
    (∫ z in Set.Ioi (0:ℝ), z^3*D z) < 0 := by
  obtain ⟨c, hc, he⟩ := skew_crossing_point hd h₁ hz h
  have hne : ∀ᵐ z : ℝ, z ≠ c := by
    rw [ae_iff]
    simp
  have haux : 0 < ∫ z in Ioi (0:ℝ), c^2*(z^1*D z) - z^3*D z := by
    apply skew_ioi_pos ((h₁.const_mul (c^2)).sub h₃)
    filter_upwards [ae_restrict_mem measurableSet_Ioi, ae_restrict_of_ae hne] with z hzp hzc
    change 0 < z at hzp
    change 0 < c^2*(z^1*D z) - z^3*D z
    rw [show c^2*(z^1*D z) - z^3*D z = z*((c-z)*(c+z)*D z) by ring]
    apply mul_pos hzp
    rcases lt_or_gt_of_ne hzc with hl | hl
    · exact mul_pos (mul_pos (sub_pos.mpr hl) (add_pos hc hzp)) (h z c hzp hl he.ge)
    have hd' : D z < 0 := lt_of_not_ge fun hp => (h c z hc hl hp).ne' he
    exact mul_pos_of_neg_of_neg (mul_neg_of_neg_of_pos (sub_neg.mpr hl) (add_pos hc hzp)) hd'
  rw [integral_sub (h₁.const_mul (c^2)) h₃, integral_mul_left, hz, mul_zero] at haux
  exact sub_pos.mp haux

end Selection
