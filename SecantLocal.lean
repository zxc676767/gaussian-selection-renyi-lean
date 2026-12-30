import SecantLast
import SecantStationary

/-! Three levels from the contact condition alone (crossfive). -/
noncomputable section
open Real Set
namespace Selection

variable {k m c d : ℝ → ℝ} {β T P : ℝ}

theorem single_secant_pair {x y : ℝ}
    (hk : ∀ t : ℝ, 0 ≤ t → HasDerivAt k (m t) t)
    (hm : ∀ t : ℝ, 0 ≤ t → HasDerivAt m (c t) t)
    (hcritical : ∀ t : ℝ, 0 < t → secantNumerator k m β t = 0 → c t < β*(m t)^2)
    (hb : 0 < β) (hx : 0 < x) (hxy : x < y) (he : gapSecant k β x = gapSecant k β y) :
    0 < secantNumerator k m β x ∧ secantNumerator k m β y < 0 := by
  have hcross {a b : ℝ} (ha : 0 < a) (hab : a < b) (hl : secantNumerator k m β a ≤ 0) :
      secantNumerator k m β b < 0 := by
    apply neg_crossing_strict hab
      (fun z hz => (secantNumerator_hasDeriv (hk z (ha.le.trans hz.1))
        (hm z (ha.le.trans hz.1)) β).continuousAt.continuousWithinAt) hl
    intro z hz hz0
    have hzp := ha.trans_le hz.1
    rw [(secantNumerator_hasDeriv (hk z hzp.le) (hm z hzp.le) β).deriv]
    exact mul_neg_of_pos_of_neg (by positivity) (sub_neg.mpr (hcritical z hzp hz0))
  have hc : ContinuousOn (gapSecant k β) (Icc x y) := by
    intro u hu
    have hu' := hx.trans_le hu.1
    exact (gapSecant_hasDeriv (hk u hu'.le) β hu').continuousAt.continuousWithinAt
  obtain ⟨z, hz, hz'⟩ := exists_deriv_eq_zero hxy hc he
  have hzp := hx.trans hz.1
  rw [(gapSecant_hasDeriv (hk z hzp.le) β hzp).deriv, div_eq_zero_iff] at hz'
  have hez := hz'.resolve_right (sq_pos_of_pos hzp).ne'
  exact ⟨lt_of_not_ge fun hn => (hcross hx hz.1 hn).ne hez, hcross hzp hz.2 hez.le⟩


/-- Region-free stationary count using a derivative test only at contacts.
In particular this does not use analyticity, tail behavior, or envelope3. -/
theorem AffinePricing.three_levels_of_contact {n : ℕ} {J : ℝ → ℝ} {p v : Fin n → ℝ}
    {η : ℝ} (h : AffinePricing J p v β T η)
    (hk : ∀ t : ℝ, 0 ≤ t → HasDerivAt (logGap J) (m t) t)
    (hm : ∀ t : ℝ, 0 ≤ t → HasDerivAt m (c t) t)
    (hc : ∀ t : ℝ, 0 < t → HasDerivAt c (d t) t)
    (hp : ∀ t : ℝ, 0 < t → 0 < m t)
    (htest : ∀ t : ℝ, 0 < t → c t = β*(m t)^2 →
      log (1 + β*t*m t) / β ≤ logGap J t → m t * d t < 2*(c t)^2) :
    ((positiveSupport p).image p).card ≤ 3 := by
  have hcritical (t : ℝ) (ht : 0 < t) :=
    secant_contact_reduction h.order (logGap_zero J (h.pos 0)) hk hm hc hp htest ht
  let S := (positiveSupport p).image p
  have hmem : ∀ a ∈ S, StationaryLevel (logGap J) β T (J 0) a := by
    intro u hu
    obtain ⟨i, hi, rfl⟩ := Finset.mem_image.mp hu
    exact h.stationary i (mem_positiveSupport.mp hi)
  let tag := levelTag (logGap J) m β T (J 0)
  have hinj {a b : ℝ} (ha : a ∈ S) (hb : b ∈ S) (hab : a < b) : tag a ≠ tag b := by
    have hu := hmem a ha
    have hv := hmem b hb
    have hap := hab.trans_le hv.2.1
    rcases hv.2.1.eq_or_lt with he | hbp
    · simp only [tag, levelTag, if_neg hap.ne, if_pos he]
      split <;> decide
    have heq := (hv.secant h.order h.mult hbp).trans (hu.secant h.order h.mult hap).symm
    obtain ⟨h1, h2⟩ := single_secant_pair hk hm hcritical h.order
      (priceGap_pos h.order h.mult hv.1 hbp) (priceGap_strict h.order h.mult (J 0) hu.1 hab) heq
    simp only [tag, levelTag, if_neg hap.ne, if_neg hbp.ne, if_neg (not_lt.mpr h2.le), if_pos h1]
    decide
  by_contra! hlt
  have hcard : (Finset.univ : Finset (Fin 3)).card < S.card := by simpa [S] using hlt
  obtain ⟨u, hu, y, hy, hne, he⟩ :=
    Finset.exists_ne_map_eq_of_card_lt_of_maps_to (f := tag) hcard (fun _ _ => Finset.mem_univ _)
  rcases lt_or_gt_of_ne hne with hh | hh
  · exact hinj hu hy hh he
  exact hinj hy hu hh he.symm

end Selection
