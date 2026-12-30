import MillsSigns

/-! A dissipative error equation with bounded forcing. We maximise
the absolute error first and apply the mean value theorem to its
square, avoiding differentiability issues at zeros. -/
noncomputable section
open Set
namespace Selection

theorem cert8_max {f : ℝ → ℝ} {E : ℝ} (he : 0 ≤ E)
    (h : ∀ t ∈ Icc (0:ℝ) 1, ∃ d : ℝ, HasDerivAt f d t ∧ f t*d ≤ E*|f t|)
    {u : ℝ} (hu : u ∈ Icc (0:ℝ) 1) :
    |f u| ≤ |f 0| + 2*E := by
  have hc : ContinuousOn f (Icc (0:ℝ) 1) :=
    fun t ht => (h t ht).choose_spec.1.continuousAt.continuousWithinAt
  obtain ⟨s,hs,hmax⟩ := isCompact_Icc.exists_isMaxOn ⟨u,hu⟩ hc.abs
  apply (show |f u| ≤ |f s| from hmax hu).trans
  rcases hs.1.eq_or_lt with rfl|hs'
  · linarith
  have hb : Icc (0:ℝ) s ⊆ Icc 0 1 := Icc_subset_Icc le_rfl hs.2
  have hf (t : ℝ) (ht : t ∈ Icc (0:ℝ) s) : DifferentiableAt ℝ (fun x => (f x)^2) t :=
    ((h t (hb ht)).choose_spec.1.pow 2).differentiableAt
  obtain ⟨t,ht,heq⟩ := exists_hasDerivAt_eq_slope (fun x => (f x)^2)
    (deriv (fun x => (f x)^2)) hs'
    (fun x hx => (hf x hx).continuousAt.continuousWithinAt)
    (fun x hx => (hf x (Ioo_subset_Icc_self hx)).hasDerivAt)
  have ht' := hb (Ioo_subset_Icc_self ht)
  obtain ⟨d,hd,hfd⟩ := h t ht'
  have htmax : |f t| ≤ |f s| := hmax ht'
  rw [(hd.pow 2).deriv,sub_zero,eq_div_iff hs'.ne'] at heq
  norm_num at heq
  have h1 : f t*d*s ≤ E*|f s| := by
    apply le_trans (mul_le_mul_of_nonneg_right hfd hs.1)
    exact (mul_le_of_le_one_right (mul_nonneg he (abs_nonneg _)) hs.2).trans
      (mul_le_mul_of_nonneg_left htmax he)
  by_contra! hx
  have hx' : 0 < |f s| := by linarith only [hx,he,abs_nonneg (f 0)]
  have h2 := mul_lt_mul_of_pos_right hx hx'
  have h3 := mul_le_mul_of_nonneg_left (show |f 0| ≤ |f s| by linarith only [hx,he])
    (abs_nonneg (f 0))
  linarith only [h1,h2,h3,heq,sq_abs (f s),sq_abs (f 0)]

theorem cert8_forcing {a x d E : ℝ} (ha : 0 ≤ a) (hd : |d+a*x| ≤ E) :
    x*d ≤ E*|x| := by
  have h := mul_le_mul_of_nonneg_right hd (abs_nonneg x)
  rw [← abs_mul] at h
  linarith only [(le_abs_self _).trans h,mul_nonneg ha (sq_nonneg x)]

end Selection
