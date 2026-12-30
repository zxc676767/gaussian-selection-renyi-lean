import SecantCritical
import RenyiLaw

/-! The level-count and multiplicity assertions derived from the score envelope,
the affine multiplier equation, and (for multiplicities only) the split test. -/
noncomputable section
open Real Set
namespace Selection

variable {k m c : ℝ → ℝ} {β T P a b : ℝ}

/-- The gap obtained by subtracting the affine multiplier equations for
the top mass P and the current mass a. -/
def priceGap (β T P a : ℝ) := T * (P^β - a^β)

/-- At a stationary level, J(-x)/J(0) is simultaneously exp(-k x)
and the ratio a/P. We impose the equality, not a count of its solutions. -/
def StationaryLevel (k : ℝ → ℝ) (β T P a : ℝ) : Prop :=
  0 < a ∧ a ≤ P ∧ a = P * exp (-k (priceGap β T P a))

theorem priceGap_strict (hb : 0 < β) (hT : 0 < T) (P : ℝ) (ha : 0 < a)
    (hab : a < b) : priceGap β T P b < priceGap β T P a :=
  mul_lt_mul_of_pos_left (sub_lt_sub_left (rpow_lt_rpow ha.le hab hb) _) hT

theorem priceGap_pos (hb : 0 < β) (hT : 0 < T) (ha : 0 < a) (hap : a < P) :
    0 < priceGap β T P a :=
  mul_pos hT (sub_pos.mpr (rpow_lt_rpow ha.le hap hb))

theorem StationaryLevel.secant (ha : StationaryLevel k β T P a) (hb : 0 < β)
    (hT : 0 < T) (hap : a < P) :
    gapSecant k β (priceGap β T P a) = 1 / (T * P^β) := by
  have hP := ha.1.trans hap
  have hpp := rpow_pos_of_pos hP β
  have hx := priceGap_pos hb hT ha.1 hap
  have he : a^β = P^β * exp (-β * k (priceGap β T P a)) := by
    calc
      _ = (P * exp (-k (priceGap β T P a)))^β := congrArg (fun u : ℝ => u^β) ha.2.2
      _ = _ := by
        rw [mul_rpow hP.le (exp_pos _).le, ← exp_mul]
        ring_nf
  unfold gapSecant
  rw [div_eq_div_iff hx.ne' (mul_pos hT hpp).ne', one_mul]
  conv_rhs => unfold priceGap
  rw [he]
  ring


theorem ScoreEnvelope.gap_pair (h : ScoreEnvelope k m c) (hb : 0 < β) (hT : 0 < T)
    (ha : StationaryLevel k β T P a) (hd : StationaryLevel k β T P b)
    (hab : a < b) (hbp : b < P) :
    0 < secantNumerator k m β (priceGap β T P b) ∧
    secantNumerator k m β (priceGap β T P a) < 0 :=
  h.pair_sign hb (priceGap_pos hb hT hd.1 hbp) (priceGap_strict hb hT P ha.1 hab)
    ((hd.secant hb hT hbp).trans (ha.secant hb hT (hab.trans hbp)).symm)

/-- A three-element codomain suffices, even if the sole lower root is critical. -/
def levelTag (k m : ℝ → ℝ) (β T P a : ℝ) : Fin 3 :=
  if a = P then 0 else if 0 < secantNumerator k m β (priceGap β T P a) then 1 else 2

theorem ScoreEnvelope.tag_ne (h : ScoreEnvelope k m c) (hb : 0 < β) (hT : 0 < T)
    (ha : StationaryLevel k β T P a) (hd : StationaryLevel k β T P b)
    (hab : a < b) : levelTag k m β T P a ≠ levelTag k m β T P b := by
  have hap := hab.trans_le hd.2.1
  rcases hd.2.1.eq_or_lt with he | hbp
  · simp only [levelTag, if_neg hap.ne, if_pos he]
    split <;> decide
  obtain ⟨h1, h2⟩ := h.gap_pair hb hT ha hd hab hbp
  simp only [levelTag, if_neg hap.ne, if_neg hbp.ne, if_neg (not_lt.mpr h2.le), if_pos h1]
  decide

theorem ScoreEnvelope.three_levels (h : ScoreEnvelope k m c) (hb : 0 < β)
    (hT : 0 < T) {n : ℕ} {p : Fin n → ℝ}
    (hs : ∀ i, 0 < p i → StationaryLevel k β T P (p i)) :
    ((positiveSupport p).image p).card ≤ 3 := by
  let S := (positiveSupport p).image p
  have hmem : ∀ a ∈ S, StationaryLevel k β T P a := by
    intro u hu
    obtain ⟨i, hi, rfl⟩ := Finset.mem_image.mp hu
    exact hs i (mem_positiveSupport.mp hi)
  by_contra! hc
  have hcard : (Finset.univ : Finset (Fin 3)).card < S.card := by simpa [S] using hc
  obtain ⟨u, hu, v, hv, hne, he⟩ :=
    Finset.exists_ne_map_eq_of_card_lt_of_maps_to (f := levelTag k m β T P)
      hcard (fun _ _ => Finset.mem_univ _)
  rcases lt_or_gt_of_ne hne with hlt | hlt
  · exact h.tag_ne hb hT (hmem u hu) (hmem v hv) hlt he
  exact h.tag_ne hb hT (hmem v hv) (hmem u hu) hlt he.symm


/-- Y'(-x), divided by P^β. -/
def splitSlope (k m : ℝ → ℝ) (β x : ℝ) : ℝ :=
  β * m x * exp (-β * k x)

theorem splitSlope_deriv (h : ScoreEnvelope k m c) (β : ℝ) (hx : 0 ≤ x) :
    HasDerivAt (fun v : ℝ => exp (-β * k (-v))) (splitSlope k m β x) (-x) := by
  have hd : HasDerivAt (fun v : ℝ => -v) (-1) (-x) := (hasDerivAt_id' (-x)).neg
  have hk : HasDerivAt k (m x) (- -x) := by simpa using h.dk x hx
  have he := ((hk.comp (-x) hd).const_mul (-β)).exp
  unfold splitSlope
  convert he using 1
  simp only [Function.comp_apply, neg_neg]
  ring

theorem StationaryLevel.split_identity (ha : StationaryLevel k β T P a) (hb : 0 < β)
    (hT : 0 < T) (hap : a < P) (m : ℝ → ℝ) :
    priceGap β T P a * (splitSlope k m β (priceGap β T P a) - 1 / (T * P^β)) =
      secantNumerator k m β (priceGap β T P a) := by
  have hx := priceGap_pos hb hT ha.1 hap
  rw [← ha.secant hb hT hap, gapSecant, mul_sub, mul_div_cancel₀ _ hx.ne']
  unfold splitSlope secantNumerator
  ring

theorem ScoreEnvelope.top_split (h : ScoreEnvelope k m c) (hb : 0 < β)
    (hT : 0 < T) (ha : StationaryLevel k β T P a) (hap : a < P)
    (hl : 1 / (T * P^β) ≤ splitSlope k m β (priceGap β T P a)) :
    splitSlope k m β (priceGap β T P P) < 1 / (T * P^β) := by
  have hx := priceGap_pos hb hT ha.1 hap
  have hs := h.above_origin hb hx
    ((mul_nonneg hx.le (sub_nonneg.mpr hl)).trans_eq (ha.split_identity hb hT hap m))
  rw [ha.secant hb hT hap] at hs
  simpa [splitSlope, priceGap, h.zero] using hs

theorem ScoreEnvelope.split_signs (h : ScoreEnvelope k m c) (hb : 0 < β)
    (hT : 0 < T) (ha : StationaryLevel k β T P a) (hd : StationaryLevel k β T P b)
    (hab : a < b) (hbp : b < P) :
    splitSlope k m β (priceGap β T P P) < 1 / (T * P^β) ∧
    1 / (T * P^β) < splitSlope k m β (priceGap β T P b) ∧
    splitSlope k m β (priceGap β T P a) < 1 / (T * P^β) := by
  obtain ⟨h1, h2⟩ := h.gap_pair hb hT ha hd hab hbp
  rw [← hd.split_identity hb hT hbp] at h1
  rw [← ha.split_identity hb hT (hab.trans hbp)] at h2
  have hm := sub_pos.mp (pos_of_mul_pos_right h1 (priceGap_pos hb hT hd.1 hbp).le)
  refine ⟨h.top_split hb hT hd hbp hm.le, hm, ?_⟩
  by_contra! hn
  exact not_lt_of_ge (mul_nonneg (priceGap_pos hb hT ha.1 (hab.trans hbp)).le
    (sub_nonneg.mpr hn)) h2


variable {n : ℕ} {p : Fin n → ℝ}

def MassRepeated (p : Fin n → ℝ) (a : ℝ) : Prop :=
  ∃ i j, i ≠ j ∧ p i = a ∧ p j = a

theorem ScoreEnvelope.middle_single (h : ScoreEnvelope k m c) (hb : 0 < β)
    (hT : 0 < T) (ha : StationaryLevel k β T P a) (hd : StationaryLevel k β T P b)
    (hab : a < b) (hbp : b < P)
    (htest : ∀ z, 0 < z → MassRepeated p z →
      splitSlope k m β (priceGap β T P z) ≤ 1 / (T * P^β)) :
    ¬ MassRepeated p b :=
  fun hr => not_le_of_gt (h.split_signs hb hT ha hd hab hbp).2.1 (htest b hd.1 hr)

theorem ScoreEnvelope.outer_single (h : ScoreEnvelope k m c) (hb : 0 < β)
    (hT : 0 < T) (ha : StationaryLevel k β T P a) (hd : StationaryLevel k β T P b)
    (hab : a < b) (hbp : b < P)
    (htest : ∀ z, 0 < z → MassRepeated p z →
      1 / (T * P^β) ≤ splitSlope k m β (priceGap β T P z)) :
    ¬ MassRepeated p P ∧ ¬ MassRepeated p a := by
  obtain ⟨ht, _, hl⟩ := h.split_signs hb hT ha hd hab hbp
  exact ⟨fun hr => not_le_of_gt ht (htest P (hd.1.trans hbp) hr),
    fun hr => not_le_of_gt hl (htest a ha.1 hr)⟩

theorem ScoreEnvelope.two_not_both_repeated (h : ScoreEnvelope k m c) (hb : 0 < β)
    (hT : 0 < T) (ha : StationaryLevel k β T P a) (hap : a < P)
    (htest : ∀ z, 0 < z → MassRepeated p z →
      1 / (T * P^β) ≤ splitSlope k m β (priceGap β T P z)) :
    ¬ (MassRepeated p P ∧ MassRepeated p a) :=
  fun hr => not_le_of_gt (h.top_split hb hT ha hap (htest a ha.1 hr.2))
    (htest P (ha.1.trans hap) hr.1)

end Selection
