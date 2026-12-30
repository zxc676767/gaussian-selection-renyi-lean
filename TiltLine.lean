import TiltInterval

/-! A secant test with no need to choose a reference measure of equal mean. -/
noncomputable section
open Real MeasureTheory Set Filter
namespace Selection

theorem tilt_line {F L W : ℝ → ℝ} (hF : Integrable F)
    (hL : Integrable (fun t => F t * L t)) (hW : Integrable (fun t => F t * W t))
    (hm : (∫ t, F t) = 0) (hmL : (∫ t, F t * L t) < 0)
    (hl : StrictMono L) (hw : Monotone W)
    (hi : ∀ a b c : ℝ, a < b → b < c → 0 < F a → 0 < F c → 0 ≤ F b)
    (hc : ∀ a b c : ℝ, a < b → b < c →
      (W b-W a)*(L c-L b) ≤ (W c-W b)*(L b-L a)) :
    (∫ t, F t * W t) ≤ 0 := by
  by_contra! h
  obtain ⟨a,b,hab,h₁,h₂,h₃⟩ := tilt_bounds hF hL hW hm hmL h hl.monotone hw hi
  rcases hab.eq_or_lt with e|hab
  · subst b
    have ha : ∀ᵐ t ∂volume, t ≠ a := by
      rw [ae_iff]
      simp
    have he : ∀ᵐ t ∂volume, 0 ≤ - F t := by
      filter_upwards [ha] with t ht
      exact neg_nonneg.mpr ((lt_or_gt_of_ne ht).elim (h₁ t) (h₂ t))
    have haz := (integral_eq_zero_iff_of_nonneg_ae he hF.neg).mp (by
      change (∫ t, - F t) = 0
      rw [integral_neg,hm,neg_zero])
    apply h.ne
    symm
    apply integral_eq_zero_of_ae
    filter_upwards [haz] with t ht
    simp [neg_eq_zero.mp ht]
  let A := L b-L a
  let B := W b-W a
  let C := A*W a-B*L a
  have hA : 0 < A := sub_pos.mpr (hl hab)
  have hB : 0 ≤ B := sub_nonneg.mpr (hw hab.le)
  have ht (t : ℝ) : A * (F t * W t) ≤ B * (F t * L t) + C * F t := by
    rw [show A*(F t*W t)=F t*(A*W t) by ring,
      show B*(F t*L t)+C*F t=F t*(B*L t+C) by ring]
    rcases lt_trichotomy t a with hta|hta|hta
    · apply mul_le_mul_of_nonpos_left _ (h₁ t hta)
      unfold C A B
      linarith only [hc t a b hta hab]
    · subst t
      unfold C
      exact le_of_eq (by ring)
    rcases lt_trichotomy t b with htb|htb|htb
    · apply mul_le_mul_of_nonneg_left _ (h₃ t hta htb)
      unfold C A B
      linarith only [hc a t b hta htb]
    · subst t
      unfold C A B
      exact le_of_eq (by ring)
    apply mul_le_mul_of_nonpos_left _ (h₂ t htb)
    unfold C A B
    linarith only [hc a b t hab htb]
  have he := integral_mono (hW.const_mul A) ((hL.const_mul B).add (hF.const_mul C)) ht
  simp only [Pi.add_apply,integral_add (hL.const_mul B) (hF.const_mul C),
    integral_mul_left,hm,mul_zero,add_zero] at he
  exact (not_le_of_gt (mul_pos hA h))
    (he.trans (mul_nonpos_of_nonneg_of_nonpos hB hmL.le))

end Selection
