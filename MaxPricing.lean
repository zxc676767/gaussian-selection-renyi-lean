import MaxSeparation
import MaxTangent

/-! Global maximizers satisfy the affine pricing equation. This
argument only uses a supporting half-space and the already proved
finite-dimensional duality, including attainment at each law. -/
noncomputable section
open MeasureTheory
namespace Selection
variable {n : ℕ} [NeZero n] {p : Fin n → ℝ} {α h : ℝ}

theorem gaussian_max_multiplier (hp : Law p) (ha : 1 < α)
    (hh : 0 < h) (ht : h < Real.log n) (he : entropy α p = h)
    (hm : IsMaxOn gaussianWidth {q | Law q ∧ entropy α q = h} p) :
    ∃ T : ℝ, 0 < T ∧ ∀ q, Law q →
      gaussianWidth q + T * powerLinear α p q ≤ gaussianWidth p + T * powerLinear α p p := by
  have hpos := gaussian_max_full_support hp ha hh he hm
  have hcap := ((gaussian_cap ha ⟨hh.le,ht.le⟩ hp).mpr ⟨he, hm⟩).2
  have hl : ∀ q, Law q → powerLinear α p p ≤ powerLinear α p q →
      gaussianWidth q ≤ gaussianWidth p := by
    intro q hq hc
    exact isMaxOn_iff.mp hcap q ⟨hq, (tangent_cap ha hp hq hc).trans_eq he⟩
  have hb : ∃ q : Fin n → ℝ, Law q ∧ gaussianWidth p < gaussianWidth q := by
    by_contra! hu
    have hmax : IsMaxOn gaussianWidth {q | Law q} p := isMaxOn_iff.mpr hu
    have heq := simplex_max_uniform (gaussianWidth_strictConcave n) gaussianWidth_perm hp hmax
    exact ht.ne (he.symm.trans ((entropy_eq_log_iff hp ha).mpr heq))
  exact max_separation hp (gaussianWidth_strictConcave n).concaveOn hl
    (fun q r a b _ => powerLinear_affine _ _ q r a b)
    hb (tangent_strict_feasible ha hp hpos (he.trans_lt ht))

theorem gaussian_support_price (hp : Law p) (hpos : ∀ i, 0 < p i)
    (c : Fin n → ℝ) (hc : ∀ q : Fin n → ℝ, Law q →
      gaussianWidth q + ∑ i, q i * c i ≤ gaussianWidth p + ∑ i, p i * c i) :
    pickMass (gaussianSpace n) (rule p (fun i x => x i) c) = p := by
  let Z : Fin n → (Fin n → ℝ) → ℝ := fun i x => x i
  have hm : ∀ i, Measurable (Z i) := fun i => measurable_pi_apply i
  obtain ⟨hz, _, ht⟩ := canonical_scores n
  have hr : Active p id := ⟨hpos, fun _ _ => rfl⟩
  let I := rule p Z c
  have hI : Measurable I := rule_measurable hm p c
  let q := pickMass (gaussianSpace n) I
  have hq : Law q := mass_law _ hI
  have he : reward (gaussianSpace n) Z I = cost (gaussianSpace n) Z id q c := by
    apply (selectionEq_iff hz hI c).mpr
    filter_upwards [rule_wins ht hr c] with x hx
    exact (hx.top hr).symm
  have hle : cost (gaussianSpace n) Z id p c ≤ gaussianWidth p := by
    have hv : cost (gaussianSpace n) Z id q c ≤ gaussianWidth q :=
      he.symm.trans_le (reward_le_width hz hI rfl)
    unfold cost at hv ⊢
    linarith [hc q hq]
  exact minimizing_mass hz hm ht hr c fun d => hle.trans (width_le_faceCost hz hp hr d)


/-- Normalize the greatest offset to zero, exactly as in the secant test. -/
theorem gaussian_max_pricing (hp : Law p) (ha : 1 < α)
    (hh : 0 < h) (ht : h < Real.log n) (he : entropy α p = h)
    (hm : IsMaxOn gaussianWidth {q | Law q ∧ entropy α q = h} p) :
    ∃ (v : Fin n → ℝ) (T η : ℝ), 0 < T ∧ (∀ i, 0 < p i) ∧
      (∃ i, v i = 0) ∧ (∀ i, v i ≤ 0 ∧ v i = η + T * p i ^ (α-1)) ∧
      pickMass (gaussianSpace n) (rule p (fun i x => x i) v) = p := by
  have hpos := gaussian_max_full_support hp ha hh he hm
  obtain ⟨T,hT,hc⟩ := gaussian_max_multiplier hp ha hh ht he hm
  let b := fun i => T * p i ^ (α-1)
  let η := -topValue b
  let v := fun i => η + b i
  obtain ⟨i,hi⟩ := topValue_attained b
  refine ⟨v,T,η,hT,hpos,⟨i,by simp [v,η,hi]⟩,fun j => ⟨?_,rfl⟩,?_⟩
  · change -topValue b + b j ≤ 0
    linarith [le_topValue b j]
  apply gaussian_support_price hp hpos v
  have hsum (q : Fin n → ℝ) (hq : Law q) :
      ∑ j, q j * v j = η + T * powerLinear α p q := by
    simp only [v, b, powerLinear, mul_add, Finset.sum_add_distrib,
      ← Finset.sum_mul, hq.2, one_mul, Finset.mul_sum]
    congr 1
    apply Finset.sum_congr rfl
    intro j _
    ring
  intro q hq
  rw [hsum q hq, hsum p hp]
  linarith [hc q hq]

end Selection
