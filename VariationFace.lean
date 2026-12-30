import GaussianCandidates

/-! Dual linear perturbations realize the objective at zero and
majorize it along every path in the same face. -/
noncomputable section
open Real MeasureTheory Filter
open scoped Topology
namespace Selection

variable {n : ℕ} {p q c : Fin n → ℝ} {r : Fin n → Fin n} {α h : ℝ}

theorem variation_active (hr : Active p r) (hs : positiveSupport q = positiveSupport p) :
    Active q r := by
  constructor
  · intro i
    apply mem_positiveSupport.mp
    rw [hs]
    exact mem_positiveSupport.mpr (hr.1 i)
  intro i hi
  apply hr.2 i
  apply mem_positiveSupport.mp
  rw [← hs]
  exact mem_positiveSupport.mpr hi

def variationOffset (c ξ : Fin n → ℝ) (t : ℝ) := fun i => c i + t*ξ i

variable [NeZero n]

def variationB (r : Fin n → Fin n) (c ξ : Fin n → ℝ) (t : ℝ) :=
  faceB (gaussianSpace n) (fun i x => x i) r (variationOffset c ξ t)

theorem PriceSolution.variation_attain (hs : PriceSolution α h p c) (hr : Active p r) :
    gaussianWidth p = cost (gaussianSpace n) (fun i x => x i) r p c := by
  obtain ⟨hz, _, ht⟩ := canonical_scores n
  have hm := rule_measurable (Z := fun i (x : Fin n → ℝ) => x i)
    (fun i => measurable_pi_apply i) p c
  exact hs.value.symm.trans ((reward_eq_faceCost_iff hz ht hs.law hr hm hs.realized c).mpr
    (Filter.EventuallyEq.refl _ _))

theorem PriceSolution.variation_min {u : ℝ → Fin n → ℝ}
    (hs : PriceSolution α h (u 0) c) (hr : Active (u 0) r)
    (hm : IsLocalMinOn gaussianWidth
      {q | Law q ∧ entropy α q = h ∧ positiveSupport q = positiveSupport (u 0)} (u 0))
    (hu : ContinuousAt u 0)
    (hf : ∀ᶠ t in 𝓝 (0:ℝ), Law (u t) ∧ entropy α (u t) = h ∧
      positiveSupport (u t) = positiveSupport (u 0)) (ξ : Fin n → ℝ) :
    IsLocalMin (fun t => cost (gaussianSpace n) (fun i x => x i) r (u t) (variationOffset c ξ t)) 0 := by
  have hl : ∀ᶠ q in 𝓝 (u 0), q ∈
      {q | Law q ∧ entropy α q = h ∧ positiveSupport q = positiveSupport (u 0)} →
      gaussianWidth (u 0) ≤ gaussianWidth q := eventually_nhdsWithin_iff.mp hm
  show ∀ᶠ t in 𝓝 (0:ℝ), cost (gaussianSpace n) (fun i x => x i) r (u 0)
    (variationOffset c ξ 0) ≤ cost (gaussianSpace n) (fun i x => x i) r (u t) (variationOffset c ξ t)
  filter_upwards [hu.eventually hl, hf] with t ht h
  rw [show variationOffset c ξ 0 = c by ext i; simp [variationOffset], ← hs.variation_attain hr]
  exact (ht h).trans (width_le_faceCost (canonical_scores n).1 h.1
    (variation_active hr h.2.2) _)

end Selection
