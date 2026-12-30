import SecantCritical

/-! Derivation of envelope3 by a tangent to the reciprocal score.
To avoid integrating a strict inequality at an endpoint we compare
antiderivatives on a compact interval instead. -/
noncomputable section
open Set Real
namespace Selection
variable {k m c d : ℝ → ℝ} {x : ℝ}

theorem reciprocal_slope_increasing
    (hm : ∀ t : ℝ, 0 < t → HasDerivAt m (c t) t)
    (hc : ∀ t : ℝ, 0 < t → HasDerivAt c (d t) t)
    (hp : ∀ t : ℝ, 0 < t → 0 < m t)
    (hineq : ∀ t ∈ Ioc 0 x, m t * d t < 2 * (c t)^2) :
    StrictMonoOn (fun t => -c t / (m t)^2) (Ioc 0 x) := by
  have hd (t : ℝ) (ht : 0 < t) :=
    (hc t ht).neg.div ((hm t ht).pow 2) (sq_pos_of_pos (hp t ht)).ne'
  apply strictMonoOn_of_deriv_pos (convex_Ioc _ _)
    (fun t ht => (hd t ht.1).continuousAt.continuousWithinAt)
  rw [interior_Ioc]
  intro t ht
  rw [(hd t ht.1).deriv]
  have hmt := hp t ht.1
  have hi := mul_pos hmt (sub_pos.mpr (hineq t ⟨ht.1, ht.2.le⟩))
  apply div_pos _ (by positivity)
  push_cast
  ring_nf at hi ⊢
  linarith

theorem score_tangent (hx : 0 < x)
    (hm : ∀ t : ℝ, 0 < t → HasDerivAt m (c t) t)
    (hp : ∀ t : ℝ, 0 < t → 0 < m t)
    (hcx : 0 < c x)
    (hi : StrictMonoOn (fun t => -c t / (m t)^2) (Ioc 0 x))
    {u : ℝ} (hu : u ∈ Ioo 0 x) :
    m u < m x / (1+(x-u)*c x/m x) := by
  let g (t : ℝ) := (m t)⁻¹ - ((m x)⁻¹ + (x-t) * c x / (m x)^2)
  have hd (t : ℝ) (ht : 0 < t) : HasDerivAt g
      (-c t / (m t)^2 - (-c x / (m x)^2)) t := by
    have h1 := (hm t ht).inv (hp t ht).ne'
    have h2 := ((((hasDerivAt_id' t).const_sub x).mul_const (c x)).div_const
      ((m x)^2)).const_add (m x)⁻¹
    convert h1.sub h2 using 1
    ring
  have ha : StrictAntiOn g (Ioc 0 x) := by
    apply strictAntiOn_of_deriv_neg (convex_Ioc _ _)
      (fun t ht => (hd t ht.1).continuousAt.continuousWithinAt)
    rw [interior_Ioc]
    intro t ht
    rw [(hd t ht.1).deriv]
    exact sub_neg.mpr (hi ⟨ht.1, ht.2.le⟩ (right_mem_Ioc.mpr hx) ht.2)
  have hit := ha (show u ∈ Ioc (0:ℝ) x from ⟨hu.1, hu.2.le⟩)
    (right_mem_Ioc.mpr hx) hu.2
  have hmx := hp x hx
  have hmu := hp u hu.1
  have hxu := sub_pos.mpr hu.2
  simp only [g, sub_self, zero_mul, zero_div, add_zero, sub_pos] at hit
  rw [lt_div_iff₀ (by positivity)]
  field_simp at hit ⊢
  rw [div_lt_div_iff₀ (by positivity) hmu] at hit
  rw [div_lt_iff₀ hmx]
  apply lt_of_mul_lt_mul_left _ hmx.le
  linarith


theorem score_envelope_of_differential (hx : 0 < x)
    (h0 : k 0 = 0) (hk : ∀ t : ℝ, 0 ≤ t → HasDerivAt k (m t) t)
    (hm : ∀ t : ℝ, 0 < t → HasDerivAt m (c t) t)
    (hc : ∀ t : ℝ, 0 < t → HasDerivAt c (d t) t)
    (hp : ∀ t : ℝ, 0 < t → 0 < m t) (hcx : 0 < c x)
    (hineq : ∀ t ∈ Ioc 0 x, m t * d t < 2 * (c t)^2) :
    k x < (m x)^2 / c x * log (1 + x*c x/m x) := by
  let g := fun t : ℝ => k t + (m x)^2 / c x * log (1 + (x-t)*c x/m x)
  have hmx := hp x hx
  have hd (t : ℝ) (ht : t ∈ Icc (0:ℝ) x) :
      HasDerivAt g (m t - m x / (1 + (x-t)*c x/m x)) t := by
    have hd1 := ((((hasDerivAt_id' t).const_sub x).mul_const (c x)).div_const (m x)).const_add 1
    have hxt := sub_nonneg.mpr ht.2
    have hpos : 0 < 1 + (x-t)*c x/m x := by positivity
    have hd2 := (hd1.log hpos.ne').const_mul ((m x)^2 / c x)
    convert (hk t ht.1).add hd2 using 1
    field_simp
    ring
  have ha : StrictAntiOn g (Icc 0 x) := by
    apply strictAntiOn_of_deriv_neg (convex_Icc _ _)
      (fun t ht => (hd t ht).continuousAt.continuousWithinAt)
    rw [interior_Icc]
    intro t ht
    rw [(hd t (Ioo_subset_Icc_self ht)).deriv]
    exact sub_neg.mpr (score_tangent hx hm hp hcx (reciprocal_slope_increasing hm hc hp hineq) ht)
  simpa [g, h0] using ha (left_mem_Icc.mpr hx.le) (right_mem_Icc.mpr hx.le) hx

theorem score_envelope_of_long (hx : 0 < x) (hpx : 0 < m x)
    (hcx : 0 < c x) (hcx' : c x < 1)
    (hbound : k x < (m x)^2 * log (1+x/m x)) :
    k x < (m x)^2 / c x * log (1 + x*c x/m x) := by
  have h' := threshold_strictAnti (div_pos hx hpx)
    (show c x ∈ Ioi 0 from hcx) (show (1:ℝ) ∈ Ioi 0 from (zero_lt_one : (0:ℝ) < 1)) hcx'
  simp only [one_mul, div_one, ← mul_div_assoc, mul_comm (c x) x] at h'
  rw [div_mul_eq_mul_div, mul_div_assoc]
  exact hbound.trans (mul_lt_mul_of_pos_left h' (sq_pos_of_pos hpx))


/-- Exact two-region reduction. The hypotheses are pointwise estimates on the
score and its derivatives, with no secant or root hypotheses. -/
theorem score_envelope_of_regions
    (h0 : k 0 = 0) (hk : ∀ t : ℝ, 0 ≤ t → HasDerivAt k (m t) t)
    (hm : ∀ t : ℝ, 0 < t → HasDerivAt m (c t) t)
    (hc : ∀ t : ℝ, 0 < t → HasDerivAt c (d t) t)
    (hp : ∀ t : ℝ, 0 < t → 0 < m t)
    (hcurve : ∀ t : ℝ, 0 < t → 0 < c t ∧ c t < 1)
    (hshort : ∀ t : ℝ, 0 < t → m t ≤ 5 ∨ 5/4 ≤ m t - t → m t * d t < 2 * (c t)^2)
    (hlong : ∀ t : ℝ, 0 < t → 5 ≤ m t → m t - t ≤ 5/4 →
      k t < (m t)^2 * log (1+t/m t)) :
    ScoreEnvelope k m c := by
  refine ⟨h0, hk, hm, hp, fun t ht => (hcurve t ht).1, ?_⟩
  intro x hx
  have hmi : StrictMonoOn m (Ioi 0) := by
    apply strictMonoOn_of_deriv_pos (convex_Ioi _)
      (fun t ht => (hm t ht).continuousAt.continuousWithinAt)
    rw [isOpen_Ioi.interior_eq]
    intro t ht
    rw [(hm t ht).deriv]
    exact (hcurve t ht).1
  have hma : StrictAntiOn (fun u : ℝ => m u - u) (Ioi 0) := by
    apply strictAntiOn_of_deriv_neg (convex_Ioi _)
      (fun t ht => ((hm t ht).sub (hasDerivAt_id' t)).continuousAt.continuousWithinAt)
    rw [isOpen_Ioi.interior_eq]
    intro t ht
    rw [((hm t ht).sub (hasDerivAt_id' t)).deriv]
    exact sub_neg.mpr (hcurve t ht).2
  by_cases hs : m x ≤ 5 ∨ 5/4 ≤ m x - x
  · apply score_envelope_of_differential hx h0 hk hm hc hp (hcurve x hx).1
    intro t ht
    apply hshort t ht.1
    exact hs.imp ((hmi.monotoneOn ht.1 hx ht.2).trans)
      (fun hh => hh.trans (hma.antitoneOn ht.1 hx ht.2))
  push_neg at hs
  exact score_envelope_of_long hx (hp x hx) (hcurve x hx).1 (hcurve x hx).2
    (hlong x hx hs.1.le hs.2.le)

end Selection
