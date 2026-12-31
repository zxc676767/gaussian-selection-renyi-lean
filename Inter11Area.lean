import NonregularArea
import ProfileRolle

noncomputable section
open Real Set Profiles
namespace Selection

/-- A comparison of slopes only across the specified height gives a square-root bound
on the two normalized endpoint defects. -/
theorem inter11_area {f d a : ℝ → ℝ} {q S β Λ W : ℝ}
    (hq : 0 < q) (hβ : 0 < β) (hS : 0 < S) (hW : 0 < W)
    (ha : ∀ t ∈ Icc 0 q, HasDerivAt a (f t * exp (-(β*t)) / S) t)
    (he : β*(a q-a 0) = Λ*(1-exp (-(β*q))))
    (hf : ∀ t ∈ Icc 0 q, HasDerivAt f (d t) t)
    (hc : ContinuousOn d (Icc 0 q))
    (h0 : f 0 = 1)
    (hv : ∀ t ∈ Icc 0 q, Λ*S ≤ f t →
      0 < d t ∧ ∀ u ∈ Icc 0 t, f u ≤ Λ*S → d u ≤ W * d t) :
    Λ*S-1 ≤ √W*(f q-Λ*S) := by
  obtain ⟨z,hz,hfz⟩ := profile_equal_point (a := a) (f := f) (Λ := Λ) hq hβ hS
    ha (by simpa only [mul_zero,neg_zero,exp_zero] using he)
  have hcross {u t : ℝ} (hu : 0 ≤ u) (hut : u < t) (ht : t ≤ q)
      (h : Λ*S ≤ f u) : Λ*S < f t := by
    have hsub : Icc u t ⊆ Icc 0 q := Icc_subset_Icc hu ht
    apply sub_neg.mp
    refine neg_crossing_strict (f := fun r => Λ*S-f r) hut
      (fun r hr => ((hf _ (hsub hr)).const_sub _).continuousAt.continuousWithinAt)
      (sub_nonpos.mpr h) ?_
    intro r hr hr'
    rw [((hf _ (hsub hr)).const_sub _).deriv]
    exact neg_neg_of_pos (hv _ (hsub hr) (sub_eq_zero.mp hr').le).1
  have hpre (t : ℝ) (ht : t ∈ Icc 0 z) : f t ≤ Λ*S := by
    rcases ht.2.eq_or_lt with e|htz
    · rw [e,hfz]
    exact le_of_not_gt fun h => hfz.le.not_lt (hcross ht.1 htz hz.2.le h.le)
  have hpost (t : ℝ) (ht : t ∈ Icc z q) : Λ*S ≤ f t := by
    rcases ht.1.eq_or_lt with e|hzt
    · rw [← e,hfz]
    exact (hcross hz.1.le hzt ht.2 hfz.ge).le
  have hu : Icc 0 z ⊆ Icc 0 q := Icc_subset_Icc_right hz.2.le
  obtain ⟨w,hw,hPw⟩ := isCompact_Icc.exists_isMaxOn (nonempty_Icc.mpr hz.1.le) (hc.mono hu)
  have hP : 0 < d w :=
    (hv _ (Ioo_subset_Icc_self hz) hfz.ge).1.trans_le (hPw (right_mem_Icc.mpr hz.1.le))
  have hw0 : Antitone (fun t => β*exp (-(β*t))) :=
    fun _ _ h => mul_le_mul_of_nonneg_left
      (exp_le_exp.mpr (neg_le_neg (mul_le_mul_of_nonneg_left h hβ.le))) hβ.le
  have hi : chordMeanPrimitive a β S Λ 0 = chordMeanPrimitive a β S Λ q := by
    simp only [chordMeanPrimitive, mul_zero, neg_zero, exp_zero]
    linarith only [congrArg (S*·) he]
  have hd := deficitSquare (K := W) (P := d w) hz.1.le hz.2.le hP hW hw0
    (by positivity) hi (fun t ht => by
      convert chordMean_derivative (f := f) (Λ := Λ) hS (ha t ht) using 1
      ring) h0 hfz
    (fun t ht => ⟨hpre _ ht,d t,hPw ht,hf _ (hu ht)⟩)
    (fun t ht => ⟨hpost _ ht,d t,
      (hv t ⟨hz.1.le.trans ht.1,ht.2⟩ (hpost _ ht)).2 w ⟨hw.1,hw.2.trans ht.1⟩ (hpre _ hw),
      hf _ ⟨hz.1.le.trans ht.1,ht.2⟩⟩)
  apply le_of_pow_le_pow_left₀ (by decide : (2:ℕ) ≠ 0)
    (mul_nonneg (sqrt_nonneg _) (sub_nonneg.mpr (hpost q (right_mem_Icc.mpr hz.2.le))))
  rw [mul_pow,sq_sqrt hW.le]
  exact hd

end Selection
