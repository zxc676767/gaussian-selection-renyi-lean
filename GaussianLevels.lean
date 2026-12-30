import GaussianCandidates
import ScoreIntegralPositive
import SecantLocal
import TwoLevelLaw

/-! The actual Gaussian integral in the secant reduction. This file
isolates the remaining scalar analytic inequalities at the calibrated
offsets. It does not posit bounds on the cardinality of stationary laws. -/
noncomputable section
open Real
namespace Selection
variable {n : ℕ} {p v : Fin n → ℝ} {α h : ℝ}

theorem PriceSolution.affine (hs : PriceSolution α h p v) (ha : 1 < α) :
    ∃ T η, AffinePricing (gaussianJ p v) p v (α-1) T η := by
  obtain ⟨T,η,hT,hc⟩ := hs.price
  exact ⟨T,η,gaussianJ_pos hs.law v, sub_pos.mpr ha, hT, hs.top, fun i hi =>
    ⟨(hc i hi).1, hs.mass i hi, (hc i hi).2⟩⟩

theorem PriceSolution.three_of_envelope (hs : PriceSolution α h p v) (ha : 1 < α)
    {m c : ℝ → ℝ} (he : ScoreEnvelope (logGap (gaussianJ p v)) m c) :
    (positiveMasses p).card ≤ 3 := by
  obtain ⟨_,_,hf⟩ := hs.affine ha
  exact he.three_levels hf.order hf.mult hf.stationary

/-- Four levels would force a contact with the wrong derivative sign.
No second-variation or split assumption on the maximizing law is needed. -/
theorem PriceSolution.four_forces_contact (hs : PriceSolution α h p v) (ha : 1 < α)
    {m c d : ℝ → ℝ} (hk : ∀ t : ℝ, 0 ≤ t → HasDerivAt (logGap (gaussianJ p v)) (m t) t)
    (hm : ∀ t : ℝ, 0 ≤ t → HasDerivAt m (c t) t)
    (hc : ∀ t : ℝ, 0 < t → HasDerivAt c (d t) t)
    (hp : ∀ t : ℝ, 0 < t → 0 < m t)
    (h4 : 3 < (positiveMasses p).card) :
    ∃ t : ℝ, 0 < t ∧ c t = (α-1)*(m t)^2 ∧
      log (1+(α-1)*t*m t)/(α-1) ≤ logGap (gaussianJ p v) t ∧
      2*(c t)^2 ≤ m t*d t := by
  obtain ⟨_,_,hf⟩ := hs.affine ha
  by_contra! hn
  exact (not_le_of_gt h4) (hf.three_levels_of_contact hk hm hc hp hn)


/-- Price differences are oriented as probability differences. -/
theorem PriceSolution.ordered (hs : PriceSolution α h p v) (ha : 1 < α)
    {i j : Fin n} (hi : 0 < p i) (hij : p i < p j) : v i < v j := by
  obtain ⟨T,η,ht,hv⟩ := hs.price
  rw [(hv i hi).2, (hv j (hi.trans hij)).2]
  exact add_lt_add_left (mul_lt_mul_of_pos_left
    (Real.rpow_lt_rpow hi.le hij (sub_pos.mpr ha)) ht) _

def scorePower (p v : Fin n → ℝ) (α : ℝ) (x : ℝ) := (gaussianJ p v x)^(α-1)

/-- Every three-level candidate makes the adjacent secants agree,
even when there are other repeated labels on the same face. -/
theorem PriceSolution.collinear (hs : PriceSolution α h p v) (ha : 1 < α)
    {i j k : Fin n} (hk : 0 < p k) (hkj : p k < p j) (hji : p j < p i) :
    (scorePower p v α (v i) - scorePower p v α (v j))/(v i - v j) =
    (scorePower p v α (v j) - scorePower p v α (v k))/(v j - v k) := by
  have hj := hk.trans hkj
  have hi := hj.trans hji
  have h₁ := sub_pos.mpr (hs.ordered ha hj hji)
  have h₂ := sub_pos.mpr (hs.ordered ha hk hkj)
  obtain ⟨T,η,_,hv⟩ := hs.price
  rw [div_eq_div_iff h₁.ne' h₂.ne']
  unfold scorePower
  rw [← hs.mass i hi, ← hs.mass j hj, ← hs.mass k hk, (hv i hi).2, (hv j hj).2, (hv k hk).2]
  ring

/-- The strict comparison is needed only at the two extreme labels
and an intermediate one. This version allows either strict sign. -/
theorem PriceSolution.two_of_unequal_secants (hs : PriceSolution α h p v) (ha : 1 < α)
    (hne : ∀ i j k, 0 < p k → p k < p j → p j < p i →
      (∀ l, 0 < p l → v k ≤ v l ∧ v l ≤ v i) →
      (scorePower p v α (v i) - scorePower p v α (v j))/(v i - v j) ≠
      (scorePower p v α (v j) - scorePower p v α (v k))/(v j - v k)) :
    (positiveMasses p).card ≤ 2 := by
  have hne' := Finset.card_pos.mp (support_pos hs.law)
  obtain ⟨i, hi, hu⟩ := Finset.exists_max_image (positiveSupport p) p hne'
  obtain ⟨k, hk, hl⟩ := Finset.exists_min_image (positiveSupport p) p hne'
  have hk' := mem_positiveSupport.mp hk
  have hbounds : ∀ l, 0 < p l → v k ≤ v l ∧ v l ≤ v i := by
    intro l h
    obtain ⟨_,_,ht,hv⟩ := hs.price
    rw [(hv k hk').2, (hv l h).2, (hv i (mem_positiveSupport.mp hi)).2]
    exact ⟨add_le_add_left (mul_le_mul_of_nonneg_left
      (rpow_le_rpow hk'.le (hl l (mem_positiveSupport.mpr h)) (sub_nonneg.mpr ha.le)) ht.le) _,
      add_le_add_left (mul_le_mul_of_nonneg_left
      (rpow_le_rpow h.le (hu l (mem_positiveSupport.mpr h)) (sub_nonneg.mpr ha.le)) ht.le) _⟩
  have hsub : positiveMasses p ⊆ ({p k, p i} : Finset ℝ) := by
    intro x hx
    obtain ⟨j,hj,rfl⟩ := mem_positiveMasses.mp hx
    have hm := mem_positiveSupport.mpr hj
    rcases (hl j hm).eq_or_lt with e|e
    · simp [e]
    rcases (hu j hm).eq_or_lt with f|f
    · simp [f]
    exact (hne i j k hk' e f hbounds (hs.collinear ha hk' e f)).elim
  exact (Finset.card_le_card hsub).trans (Finset.card_le_two)

end Selection
