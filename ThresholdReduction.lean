import ThresholdSecant
import GaussianLevels

/-! Stationary laws with a wide offset range reduce to two values.
The residual test only concerns bounded ranges and the extreme labels. -/
noncomputable section
open Real SharpGap
namespace Selection

variable {n : ℕ} {p v : Fin n → ℝ} {α h : ℝ}

theorem PriceSolution.two_of_large_gap (hs : PriceSolution α h p v) (ha : 123/100 ≤ α)
    {r s : Fin n} (hr : 0 < p r) (hs' : 0 < p s) (hg : 9/2 ≤ v r - v s) :
    (positiveMasses p).card ≤ 2 := by
  have hα : 1 < α := by linarith
  apply hs.two_of_unequal_secants hα
  intro i j k hk hkj hji hu
  have hj := hk.trans hkj
  have hi := hj.trans hji
  have he : i ≠ j := by
    intro e
    subst i
    exact lt_irrefl _ hji
  have h1 := hs.ordered hα hj hji
  have h2 := hs.ordered hα hk hkj
  have hd : 9/2 ≤ v i - v k := by linarith [(hu r hr).2,(hu s hs').1]
  have hh := large_gap_secant hs.law hi hj he h1.le h2.le hd (β := α-1) (by linarith)
  simp only [divided,if_neg h1.ne,if_neg h2.ne,sub_pos] at hh
  exact hh.ne'

theorem PriceSolution.short_if_three (hs : PriceSolution α h p v) (ha : 123/100 ≤ α)
    (hm : 2 < (positiveMasses p).card) (i : Fin n) (hi : 0 < p i) :
    -(9/2) < v i ∧ v i ≤ 0 := by
  obtain ⟨_,_,_,hp⟩ := hs.price
  refine ⟨?_,(hp i hi).1⟩
  obtain ⟨j,hj,hz⟩ := hs.top
  by_contra! hle
  exact (not_le_of_gt hm) (hs.two_of_large_gap ha hj hi (by linarith))

theorem PriceSolution.two_of_compact_test (hs : PriceSolution α h p v) (ha : 123/100 ≤ α)
    (hc : (∀ i, 0 < p i → -(9/2) < v i ∧ v i ≤ 0) →
      ∀ i j k, 0 < p k → p k < p j → p j < p i →
        (∀ l, 0 < p l → v k ≤ v l ∧ v l ≤ v i) →
        0 < divided (scorePower p v α) (v i) (v j) - divided (scorePower p v α) (v j) (v k)) :
    (positiveMasses p).card ≤ 2 := by
  by_contra! hm
  have hα : 1 < α := by linarith
  apply (not_le_of_gt hm)
  apply hs.two_of_unequal_secants hα
  intro i j k hk hkj hji hu
  have he := hc (hs.short_if_three ha hm) i j k hk hkj hji hu
  have h1 := hs.ordered hα (hk.trans hkj) hji
  have h2 := hs.ordered hα hk hkj
  simp only [divided,if_neg h1.ne,if_neg h2.ne,sub_pos] at he
  exact he.ne'

theorem scorePower_secant_transfer (hp : Law p) (v : Fin n → ℝ)
    {a b c γ : ℝ} (hab : b ≤ a) (hbc : c ≤ b) (hg : 1 < γ) (ha : γ ≤ α)
    (hc : 0 < divided (scorePower p v γ) a b - divided (scorePower p v γ) b c) :
    0 < divided (scorePower p v α) a b - divided (scorePower p v α) b c := by
  have hJ := gaussianJ_differentiable hp v
  have hpos := gaussianJ_pos hp v
  unfold scorePower at *
  rw [rise_divided hJ hpos hab (γ-1), fall_divided hJ hpos hbc (γ-1), sub_pos] at hc
  rw [rise_divided hJ hpos hab (α-1), fall_divided hJ hpos hbc (α-1), sub_pos]
  apply mul_lt_mul_of_pos_left _ (rpow_pos_of_pos (hpos b) _)
  exact secant_beta (sub_pos.mpr hg) (sub_le_sub_right ha 1)
    (sub_nonneg.mpr hab) (sub_nonneg.mpr hbc)
    (lt_of_mul_lt_mul_left hc (rpow_pos_of_pos (hpos b) _).le)

/-- The entire stationary two-level problem above the claimed threshold
is reduced to the single order itself on a bounded box. -/
theorem PriceSolution.two_of_triad_test (hs : PriceSolution α h p v) (ha : triadOrder ≤ α)
    (hc : (∀ i, 0 < p i → -(9/2) < v i ∧ v i ≤ 0) →
      ∀ i j k, 0 < p k → p k < p j → p j < p i →
        (∀ l, 0 < p l → v k ≤ v l ∧ v l ≤ v i) →
        0 < divided (scorePower p v triadOrder) (v i) (v j) -
          divided (scorePower p v triadOrder) (v j) (v k)) :
    (positiveMasses p).card ≤ 2 := by
  have hg : 1 < triadOrder := by linarith [triad_interval.1]
  have hα := hg.trans_le ha
  apply hs.two_of_compact_test (by linarith [triad_interval.1])
  intro hr i j k hk hkj hji hu
  exact scorePower_secant_transfer hs.law v (hs.ordered hα (hk.trans hkj) hji).le
    (hs.ordered hα hk hkj).le hg ha (hc hr i j k hk hkj hji hu)

end Selection
