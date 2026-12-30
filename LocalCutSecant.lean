import ShortClose
import FisherHull

/-! Location of a bad contact inside a chosen triple of nonzero gaps. -/
noncomputable section
open Real Set Filter
open scoped Topology
namespace Selection

theorem localCut_min {f w D : ℝ → ℝ} {a b : ℝ}
    (hc : ContinuousOn f (Ici 0))
    (hd : ∀ t : ℝ, 0 < t → HasDerivAt f (w t * D t) t)
    (hw : ∀ t : ℝ, 0 < t → 0 < w t)
    (hD : ∀ t : ℝ, 0 < t → ContinuousAt D t)
    (ha : 0 < a) (hab : a < b) (h0 : f a = f 0) (h1 : f b = f 0) :
    ∃ t ∈ Ioo 0 b, IsMinOn f (Icc 0 b) t ∧ D t = 0 ∧ 0 ≤ deriv D t := by
  obtain ⟨u,hu,hm⟩ := isCompact_Icc.exists_isMinOn (nonempty_Icc.mpr (ha.trans hab).le)
    (hc.mono Icc_subset_Ici_self)
  have H : ∃ t ∈ Ioo 0 b, IsMinOn f (Icc 0 b) t := by
    rcases (isMinOn_iff.mp hm 0 (left_mem_Icc.mpr (ha.trans hab).le)).eq_or_lt with he|he
    · refine ⟨a,⟨ha,hab⟩,isMinOn_iff.mpr ?_⟩
      intro y hy
      rw [h0,← he]
      exact isMinOn_iff.mp hm y hy
    exact ⟨u,⟨lt_of_le_of_ne hu.1 (fun e => he.ne (congrArg f e.symm)),
      lt_of_le_of_ne hu.2 (fun e => he.ne ((congrArg f e).trans h1))⟩,hm⟩
  obtain ⟨t,ht,hmin⟩ := H
  have he := (mul_eq_zero.mp ((hmin.isLocalMin (Icc_mem_nhds ht.1 ht.2)).hasDerivAt_eq_zero
    (hd t ht.1))).resolve_left (hw t ht.1).ne'
  refine ⟨t,ht,hmin,he,?_⟩
  by_contra! hn
  obtain ⟨v,hv,hlt⟩ := left_drop_of_factor hc hd hw hD ht.1 he.ge (fun _ => hn)
  exact (not_lt_of_ge (isMinOn_iff.mp hmin v ⟨hv.1,(hv.2.trans ht.2).le⟩)) hlt

variable {k m c d : ℝ → ℝ} {β x y z : ℝ}

theorem localCut_zero (hk : ∀ t : ℝ, 0 ≤ t → HasDerivAt k (m t) t)
    (hx : 0 < x) (hxy : x < y) (he : gapSecant k β x = gapSecant k β y) :
    ∃ u ∈ Ioo x y, secantNumerator k m β u = 0 := by
  have hc : ContinuousOn (gapSecant k β) (Icc x y) := by
    intro u hu
    have hu' := hx.trans_le hu.1
    exact (gapSecant_hasDeriv (hk u hu'.le) β hu').continuousAt.continuousWithinAt
  obtain ⟨u,hu,hg⟩ := exists_deriv_eq_zero hxy hc he
  have hup := hx.trans hu.1
  rw [(gapSecant_hasDeriv (hk u hup.le) β hup).deriv, div_eq_zero_iff] at hg
  exact ⟨u,hu,hg.resolve_right (sq_pos_of_pos hup).ne'⟩

theorem localCut_triple (hb : 0 < β)
    (h0 : k 0 = 0) (hk : ∀ t : ℝ, 0 ≤ t → HasDerivAt k (m t) t)
    (hm : ∀ t : ℝ, 0 ≤ t → HasDerivAt m (c t) t)
    (hc : ∀ t : ℝ, 0 < t → HasDerivAt c (d t) t)
    (hp : ∀ t : ℝ, 0 < t → 0 < m t)
    (hx : 0 < x) (hxy : x < y) (hyz : y < z)
    (he : gapSecant k β x = gapSecant k β y)
    (he' : gapSecant k β y = gapSecant k β z) :
    ∃ b ∈ Ioo y z, secantNumerator k m β b = 0 ∧
      ∃ t ∈ Ioo 0 b, IsMinOn (secantNumerator k m β) (Icc 0 b) t ∧
        c t = β*(m t)^2 ∧ log (1+β*t*m t)/β ≤ k t ∧ 2*(c t)^2 ≤ m t*d t := by
  obtain ⟨a,ha,ha'⟩ := localCut_zero hk hx hxy he
  obtain ⟨b,hb',hb0⟩ := localCut_zero hk (hx.trans hxy) hyz he'
  let D := fun t => c t - β*(m t)^2
  let w := fun t => β * t * exp (-β * k t)
  have hdc (t : ℝ) (ht : 0 < t) :
      HasDerivAt D (d t - β * (2 * m t * c t)) t := by
    simpa [D] using (hc t ht).sub (((hm t ht.le).pow 2).const_mul β)
  have hf : ContinuousOn (secantNumerator k m β) (Ici 0) :=
    fun t ht => (secantNumerator_hasDeriv (hk t ht) (hm t ht) β).continuousAt.continuousWithinAt
  have hz : secantNumerator k m β 0 = 0 := by simp [secantNumerator, h0]
  obtain ⟨t,ht,hmin,hD,hd⟩ := localCut_min (D := D) (w := w) hf
    (fun t ht => secantNumerator_hasDeriv (hk t ht.le) (hm t ht.le) β)
    (fun t ht => by unfold w; positivity) (fun t ht => (hdc t ht).continuousAt)
    (hx.trans ha.1) (ha.2.trans hb'.1) (ha'.trans hz.symm) (hb0.trans hz.symm)
  have hmt := hp t ht.1
  have hct : c t = β*(m t)^2 := sub_eq_zero.mp hD
  refine ⟨b,hb',hb0,t,ht,hmin,hct,?_,?_⟩
  · have hft := isMinOn_iff.mp hmin 0 (left_mem_Icc.mpr (ht.1.trans ht.2).le)
    rw [hz, secantNumerator, sub_nonpos, neg_mul, exp_neg, inv_mul_eq_div,
      div_le_iff₀ (exp_pos _), one_mul] at hft
    rw [div_le_iff₀ hb, mul_comm (k t)]
    have ht' := ht.1
    exact (log_le_iff_le_exp (by positivity)).mpr hft
  rw [(hdc t ht.1).deriv,sub_nonneg] at hd
  have h := mul_le_mul_of_nonneg_left hd hmt.le
  rw [hct] at h ⊢
  linarith

end Selection
