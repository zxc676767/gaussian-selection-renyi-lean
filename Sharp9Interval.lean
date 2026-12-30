import TiltSharp

/-! Localized versions of the weighted derivative comparison and the
secant lemma. Only points strictly between the extreme prices occur
in the hypothesis on the margin. -/
noncomputable section
open Real Set SharpGap
namespace Selection

theorem sharp9_ratio {a b : ℝ} {J : ℝ → ℝ} (hp : ∀ t, 0 < J t)
    (hd : Differentiable ℝ J) (hd2 : Differentiable ℝ (deriv J))
    {β κ : ℝ} (hb : 0 < β)
    (hw : ∀ t ∈ Icc a b, 0 < 1-κ*t^2/2)
    (hm : ∀ t ∈ Ioo a b, 0 < tiltMargin J β κ t) :
    StrictMonoOn (fun t => deriv (fun y => J y ^ β) t / (1-κ*t^2/2))
      (Icc a b) := by
  have hD (t : ℝ) : HasDerivAt (fun y => 1-κ*y^2/2) (-(κ*t)) t := by
    convert ((((hasDerivAt_id' t).pow 2).const_mul κ).div_const 2).const_sub (1:ℝ) using 1
    norm_num
    ring
  have hF (t : ℝ) (ht : t ∈ Icc a b) :
      HasDerivAt (fun y => deriv (fun u => J u ^ β) y / (1-κ*y^2/2))
        (β * J t ^ (β-1-1) * tiltMargin J β κ t / (1-κ*t^2/2)^2) t := by
    convert (short_power_second hp hd (hd2 t).hasDerivAt β).div (hD t) (hw t ht).ne' using 1
    rw [((hd t).hasDerivAt.rpow_const (p := β) (Or.inl (hp t).ne')).deriv,
      show J t ^ (β-1) = J t ^ (β-1-1) * J t by
        rw [← Real.rpow_add_one (hp t).ne', sub_add_cancel]]
    unfold tiltMargin
    ring
  refine strictMonoOn_of_deriv_pos (convex_Icc _ _)
    (fun t ht => (hF t ht).continuousAt.continuousWithinAt) ?_
  intro t ht
  rw [interior_Icc] at ht
  have he := Ioo_subset_Icc_self ht
  rw [(hF t he).deriv]
  exact div_pos (mul_pos (mul_pos hb (rpow_pos_of_pos (hp _) _)) (hm t ht))
    (sq_pos_of_pos (hw t he))

theorem sharp9_secant {a b c : ℝ} {Y : ℝ → ℝ} (hd : Differentiable ℝ Y)
    {κ : ℝ} (hk : 0 ≤ κ) (hu : κ < 2/9)
    (hm : StrictMonoOn (fun t => deriv Y t / (1-κ*t^2/2)) (Icc c a))
    (hc : -3 ≤ c) (ha : a ≤ 3)
    (hcb : c ≤ b) (hba : b ≤ a) (hca : c < a)
    (hs : (a+b+c)*deriv Y b ≤ 0) :
    0 < divided Y a b - divided Y b c := by
  let r := deriv Y b / (1-κ*b^2/2)
  let P := fun x y : ℝ => r*(1-κ*(x^2+x*y+y^2)/6)
  have hb : b ∈ Icc (-3 : ℝ) 3 := ⟨hc.trans hcb, hba.trans ha⟩
  have hpos := tilt_weight_pos hk hu hb
  have hsame : divided Y b b = P b b := by
    rw [divided,if_pos rfl]
    unfold P
    rw [show 1-κ*(b^2+b*b+b^2)/6 = 1-κ*b^2/2 by ring]
    exact (div_mul_cancel₀ _ hpos.ne').symm
  have hleft (hlt : c < b) : divided Y b c < P b c := by
    obtain ⟨t,ht,he⟩ := tilt_weight_mvt hd κ r hlt
    have ht' : t ∈ Icc (-3 : ℝ) 3 := ⟨hc.trans ht.1.le, ht.2.le.trans hb.2⟩
    have ht'' : deriv Y t / (1-κ*t^2/2) < r := hm ⟨ht.1.le,ht.2.le.trans hba⟩ ⟨hcb,hba⟩ ht.2
    exact sub_neg.mp (he.trans_lt
      (sub_neg.mpr ((div_lt_iff₀ (tilt_weight_pos hk hu ht')).mp ht'')))
  have hright (hlt : b < a) : P a b < divided Y a b := by
    obtain ⟨t,ht,he⟩ := tilt_weight_mvt hd κ r hlt
    have ht' : t ∈ Icc (-3 : ℝ) 3 := ⟨hb.1.trans ht.1.le, ht.2.le.trans ha⟩
    have ht'' : r < deriv Y t / (1-κ*t^2/2) := hm ⟨hcb,hba⟩ ⟨hcb.trans ht.1.le,ht.2.le⟩ ht.1
    exact sub_pos.mp (he.symm.trans_gt
      (sub_pos.mpr ((lt_div_iff₀ (tilt_weight_pos hk hu ht')).mp ht'')))
  have havg : P b c ≤ P a b := by
    have hs' : (a+b+c)*r ≤ 0 := by
      unfold r
      rw [← mul_div_assoc]
      exact div_nonpos_of_nonpos_of_nonneg hs hpos.le
    unfold P
    linarith only [mul_nonpos_of_nonneg_of_nonpos
      (mul_nonneg hk (sub_nonneg.mpr hca.le)) hs']
  rw [sub_pos]
  rcases hcb.eq_or_lt with e|e
  · subst c
    exact hsame.trans_lt (havg.trans_lt (hright hca))
  refine (hleft e).trans_le (havg.trans ?_)
  rcases hba.eq_or_lt with f|f
  · subst a
    exact hsame.symm.le
  exact (hright f).le

theorem sharp9_margin_secant {F : ℝ → ℝ} (hp : ∀ t, 0 < F t)
    (hd : Differentiable ℝ F) (hd2 : Differentiable ℝ (deriv F))
    {a b c z β κ : ℝ} (hb : 0 < β) (hk : 0 ≤ κ) (hu : κ < 2/9)
    (hcb : c ≤ b) (hba : b ≤ a) (hca : c < a)
    (ha : a-z ≤ 3) (hc : -3 ≤ c-z) (hz : a+b+c = 3*z)
    (h : ∀ t ∈ Ioo (c-z) (a-z), 0 < tiltMargin (fun y => F (z+y)) β κ t) :
    0 < divided (fun t => F t ^ β) a b - divided (fun t => F t ^ β) b c := by
  let J := fun t => F (z+t)
  have hJ : Differentiable ℝ J := fun t => (tilt_translate hd z t).differentiableAt
  have h2 : Differentiable ℝ (deriv J) := by
    rw [show deriv J = fun t => deriv F (z+t) from funext fun t => (tilt_translate hd z t).deriv]
    exact fun t => (tilt_translate hd2 z t).differentiableAt
  have hY : Differentiable ℝ (fun t => F t ^ β) :=
    fun t => ((hd t).hasDerivAt.rpow_const (Or.inl (hp _).ne')).differentiableAt
  have hY' : Differentiable ℝ (fun t => J t ^ β) :=
    fun t => ((hJ t).hasDerivAt.rpow_const (Or.inl (hp _).ne')).differentiableAt
  have hm := sharp9_ratio (J := J) (fun t => hp _) hJ h2 hb
    (fun _ ht => tilt_weight_pos hk hu ⟨hc.trans ht.1,ht.2.trans ha⟩) h
  rw [← tilt_translate_divided hY z a b, ← tilt_translate_divided hY z b c]
  apply sharp9_secant (b := b-z) hY' hk hu hm hc ha
    (sub_le_sub_right hcb z) (sub_le_sub_right hba z) (sub_lt_sub_right hca z)
  rw [show a-z+(b-z)+(c-z) = 0 by linarith,zero_mul]

end Selection
