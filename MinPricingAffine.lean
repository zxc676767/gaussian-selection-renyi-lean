import MinPricingDirection

/-! The kernel argument recovering one common Lagrange multiplier.
The strict directional inequality is used in both orientations.
No constraint qualification at inactive coordinates is needed. -/
noncomputable section
namespace Selection
variable {n : ℕ} {p g c d e : Fin n → ℝ} {i j : Fin n}

def activeDifference (i j : Fin n) (k : Fin n) : ℝ :=
  (if k = i then 1 else 0) - (if k = j then 1 else 0)

theorem activeDifference_direction (hi : 0 < p i) (hj : 0 < p j) :
    faceDirection p (activeDifference i j) := by
  constructor
  · intro k hk
    have hki : k ≠ i := by rintro rfl; exact hi.ne' hk
    have hkj : k ≠ j := by rintro rfl; exact hj.ne' hk
    simp [activeDifference, hki, hkj]
  simp [activeDifference, Finset.sum_sub_distrib]

theorem activeDifference_pair (i j : Fin n) (c : Fin n → ℝ) :
    pricePair (activeDifference i j) c = c i - c j := by
  simp [pricePair, activeDifference, sub_mul, ite_mul, Finset.sum_sub_distrib]

theorem faceDirection.sub_mul (hd : faceDirection p d) (he : faceDirection p e) (a : ℝ) :
    faceDirection p (fun i => d i - a * e i) := by
  constructor
  · intro i hi
    simp [hd.1 i hi, he.1 i hi]
  simp [Finset.sum_sub_distrib, ← Finset.mul_sum, hd.2, he.2]

theorem pricePair_sub_mul (d e c : Fin n → ℝ) (a : ℝ) :
    pricePair (fun i => d i - a * e i) c = pricePair d c - a * pricePair e c := by
  simp only [pricePair, sub_mul, mul_assoc, Finset.sum_sub_distrib, Finset.mul_sum]

theorem priceKernel (h : ∀ d, faceDirection p d → pricePair d g < 0 → pricePair d c < 0)
    (hd : faceDirection p d) (hc : pricePair d c = 0) : pricePair d g = 0 := by
  rcases lt_trichotomy (pricePair d g) 0 with hl | he | hg
  · exact ((h d hd hl).ne hc).elim
  · exact he
  have hneg : faceDirection p (fun i => - d i) := by
    exact ⟨fun i hi => by simp only [hd.1 i hi, neg_zero], by simp [Finset.sum_neg_distrib, hd.2]⟩
  have hflip (a : Fin n → ℝ) : pricePair (fun i => - d i) a = -pricePair d a := by
    simp [pricePair, Finset.sum_neg_distrib]
  have he := h _ hneg (by rw [hflip]; exact neg_neg_of_pos hg)
  rw [hflip, hc, neg_zero] at he
  exact (lt_irrefl _ he).elim


theorem affine_of_priceDirection (hi : 0 < p i) (hj : 0 < p j) (hij : g i < g j)
    (h : ∀ d, faceDirection p d → pricePair d g < 0 → pricePair d c < 0) :
    ∃ η T : ℝ, 0 < T ∧ ∀ k, 0 < p k → c k = η + T * g k := by
  have hdiff : c i < c j := by
    have hs := h _ (activeDifference_direction hi hj) (by
      rw [activeDifference_pair]; exact sub_neg.mpr hij)
    rwa [activeDifference_pair, sub_neg] at hs
  have hg := sub_pos.mpr hij
  have hc := sub_pos.mpr hdiff
  let T := (c j - c i) / (g j - g i)
  refine ⟨c i - T * g i, T, div_pos hc hg, ?_⟩
  intro k hk
  let a := (c k - c i) / (c j - c i)
  have hd := (activeDifference_direction hk hi).sub_mul (activeDifference_direction hj hi) a
  have hz := priceKernel h hd (by
    rw [pricePair_sub_mul, activeDifference_pair, activeDifference_pair]
    exact sub_eq_zero.mpr (div_mul_cancel₀ _ hc.ne').symm)
  rw [pricePair_sub_mul, activeDifference_pair, activeDifference_pair, sub_eq_zero] at hz
  unfold a at hz
  rw [div_mul_eq_mul_div, eq_div_iff hc.ne'] at hz
  have he : c k - c i = T * (g k - g i) := by
    rw [show T = (c j - c i) / (g j - g i) from rfl, div_mul_eq_mul_div, eq_div_iff hg.ne']
    linarith
  linarith

variable [NeZero n] {r : Fin n → Fin n} {α : ℝ}

/-- Every optimal price on a nonuniform minimizing face is affine in
p^(α-1), with a strictly positive coefficient. -/
theorem gaussian_min_price (ha : 1 < α) (hp : Law p) (hr : Active p r)
    (hmin : IsMinOn gaussianWidth {q | Law q ∧ entropy α q = entropy α p} p)
    (hc : ∀ u, gaussianFaceCost r p c ≤ gaussianFaceCost r p u)
    (hi : 0 < p i) (hij : p i < p j) :
    ∃ η T : ℝ, 0 < T ∧ ∀ k, 0 < p k → c k = η + T * (p k)^(α-1) :=
  affine_of_priceDirection (g := massWeight p α) hi (hi.trans hij)
    (Real.rpow_lt_rpow hi.le hij (sub_pos.mpr ha))
    (fun _ => minPrice_direction ha hp hr hmin hc)

end Selection
