import SecantLevels
import SecantEnvelope

/-! Translation of the affine equation and split inequalities to the
secant notation. All masses and offsets remain indexed by Fin n. -/
noncomputable section
open Real
namespace Selection

def logGap (J : ℝ → ℝ) (x : ℝ) := log (J 0 / J (-x))

variable {n : ℕ} {J m c d : ℝ → ℝ} {p v : Fin n → ℝ} {β T η : ℝ}

theorem logGap_zero (J : ℝ → ℝ) (hJ : 0 < J 0) : logGap J 0 = 0 := by
  simp [logGap, hJ.ne']

/-- The hypotheses use a top offset normalized to zero. All other
coordinates are required to obey the same pricing equation. -/
structure AffinePricing (J : ℝ → ℝ) (p v : Fin n → ℝ) (β T η : ℝ) : Prop where
  pos : ∀ y, 0 < J y
  order : 0 < β
  mult : 0 < T
  top : ∃ i, 0 < p i ∧ v i = 0
  price : ∀ i, 0 < p i → v i ≤ 0 ∧ p i = J (v i) ∧ v i = η + T * (p i)^β

theorem AffinePricing.price_diff (h : AffinePricing J p v β T η) {i : Fin n} (hi : 0 < p i) :
    priceGap β T (J 0) (p i) = -v i := by
  obtain ⟨j, hj, hj0⟩ := h.top
  obtain ⟨_, hpm, hvm⟩ := h.price j hj
  rw [hj0] at hpm
  rw [hj0, hpm] at hvm
  unfold priceGap
  linarith [(h.price i hi).2.2]

theorem AffinePricing.stationary (h : AffinePricing J p v β T η)
    (i : Fin n) (hi : 0 < p i) : StationaryLevel (logGap J) β T (J 0) (p i) := by
  have hd := h.price_diff hi
  obtain ⟨hv, he, _⟩ := h.price i hi
  refine ⟨hi, ?_, ?_⟩
  · by_contra! hg
    have hn := priceGap_strict h.order h.mult (J 0) (h.pos 0) hg
    rw [hd, priceGap, sub_self, mul_zero] at hn
    linarith
  rw [hd, logGap, neg_neg, exp_neg, exp_log (div_pos (h.pos 0) (h.pos (v i))), inv_div,
    mul_div_cancel₀ _ (h.pos 0).ne']
  exact he


theorem AffinePricing.split_deriv (h : AffinePricing J p v β T η)
    (he : ScoreEnvelope (logGap J) m c) {i : Fin n} (hi : 0 < p i) :
    deriv (fun t => (J t)^β) (v i) =
      (J 0)^β * splitSlope (logGap J) m β (priceGap β T (J 0) (p i)) := by
  have heq : (fun t => (J t)^β) =
      (fun t => (J 0)^β * exp (-β * logGap J (-t))) := by
    ext t
    rw [rpow_def_of_pos (h.pos t), rpow_def_of_pos (h.pos 0), logGap, neg_neg,
      log_div (h.pos 0).ne' (h.pos t).ne', ← exp_add]
    ring_nf
  have hd := (splitSlope_deriv he β (neg_nonneg.mpr (h.price i hi).1)).const_mul ((J 0)^β)
  rw [neg_neg] at hd
  rw [heq, h.price_diff hi]
  exact hd.deriv

theorem AffinePricing.threshold_identity (h : AffinePricing J p v β T η) :
    1 / T = (J 0)^β * (1 / (T * (J 0)^β)) := by
  have hp := rpow_pos_of_pos (h.pos 0) β
  have ht := h.mult
  field_simp

theorem AffinePricing.max_split (h : AffinePricing J p v β T η)
    (he : ScoreEnvelope (logGap J) m c)
    (htest : ∀ i j, i ≠ j → 0 < p i → p i = p j →
      deriv (fun t => (J t)^β) (v i) ≤ 1 / T) :
    ∀ a, 0 < a → MassRepeated p a →
      splitSlope (logGap J) m β (priceGap β T (J 0) a) ≤ 1 / (T * (J 0)^β) := by
  rintro a ha ⟨i, j, hij, hi, hj⟩
  have hip := ha.trans_eq hi.symm
  have hle := htest i j hij hip (hi.trans hj.symm)
  rw [h.split_deriv he hip, hi, h.threshold_identity] at hle
  exact le_of_mul_le_mul_left hle (rpow_pos_of_pos (h.pos 0) β)

theorem AffinePricing.min_split (h : AffinePricing J p v β T η)
    (he : ScoreEnvelope (logGap J) m c)
    (htest : ∀ i j, i ≠ j → 0 < p i → p i = p j →
      1 / T ≤ deriv (fun t => (J t)^β) (v i)) :
    ∀ a, 0 < a → MassRepeated p a →
      1 / (T * (J 0)^β) ≤ splitSlope (logGap J) m β (priceGap β T (J 0) a) := by
  rintro a ha ⟨i, j, hij, hi, hj⟩
  have hip := ha.trans_eq hi.symm
  have hle := htest i j hij hip (hi.trans hj.symm)
  rw [h.split_deriv he hip, hi, h.threshold_identity] at hle
  exact le_of_mul_le_mul_left hle (rpow_pos_of_pos (h.pos 0) β)


/-- The three-level count from affine pricing, the bounded-region
differential inequality, and the long-gap estimate (L). -/
theorem AffinePricing.three_levels_of_regions (h : AffinePricing J p v β T η)
    (hk : ∀ t : ℝ, 0 ≤ t → HasDerivAt (logGap J) (m t) t)
    (hm : ∀ t : ℝ, 0 < t → HasDerivAt m (c t) t)
    (hc : ∀ t : ℝ, 0 < t → HasDerivAt c (d t) t)
    (hp : ∀ t : ℝ, 0 < t → 0 < m t)
    (hcurve : ∀ t : ℝ, 0 < t → 0 < c t ∧ c t < 1)
    (hshort : ∀ t : ℝ, 0 < t → m t ≤ 5 ∨ 5/4 ≤ m t - t → m t * d t < 2 * (c t)^2)
    (hlong : ∀ t : ℝ, 0 < t → 5 ≤ m t → m t - t ≤ 5/4 →
      logGap J t < (m t)^2 * log (1+t/m t)) :
    ((positiveSupport p).image p).card ≤ 3 := by
  have he := score_envelope_of_regions (logGap_zero J (h.pos 0)) hk hm hc hp hcurve hshort hlong
  exact he.three_levels h.order h.mult h.stationary


theorem AffinePricing.max_middle_single (h : AffinePricing J p v β T η)
    (he : ScoreEnvelope (logGap J) m c)
    (htest : ∀ i j, i ≠ j → 0 < p i → p i = p j →
      deriv (fun t => (J t)^β) (v i) ≤ 1 / T)
    {i j : Fin n} (hi : 0 < p i) (hij : p i < p j) (hj : p j < J 0) :
    ¬ MassRepeated p (p j) :=
  he.middle_single h.order h.mult (h.stationary i hi) (h.stationary j (hi.trans hij))
    hij hj (h.max_split he htest)

theorem AffinePricing.min_outer_single (h : AffinePricing J p v β T η)
    (he : ScoreEnvelope (logGap J) m c)
    (htest : ∀ i j, i ≠ j → 0 < p i → p i = p j →
      1 / T ≤ deriv (fun t => (J t)^β) (v i))
    {i j : Fin n} (hi : 0 < p i) (hij : p i < p j) (hj : p j < J 0) :
    ¬ MassRepeated p (J 0) ∧ ¬ MassRepeated p (p i) :=
  he.outer_single h.order h.mult (h.stationary i hi) (h.stationary j (hi.trans hij))
    hij hj (h.min_split he htest)

theorem AffinePricing.min_not_both_repeated (h : AffinePricing J p v β T η)
    (he : ScoreEnvelope (logGap J) m c)
    (htest : ∀ i j, i ≠ j → 0 < p i → p i = p j →
      1 / T ≤ deriv (fun t => (J t)^β) (v i))
    {i : Fin n} (hi : 0 < p i) (htop : p i < J 0) :
    ¬ (MassRepeated p (J 0) ∧ MassRepeated p (p i)) :=
  he.two_not_both_repeated h.order h.mult (h.stationary i hi) htop (h.min_split he htest)

end Selection
