import VariationMin
import VariationRate

/-! Dual probe along a feasible curve on a fixed finite face. -/
noncomputable section
open Real Filter
open scoped Topology
namespace Selection

variable {n : ℕ} {s : Finset (Fin n)} {c ξ : Fin n → ℝ}
  {u w : ℝ → Fin n → ℝ} {α T η H : ℝ} {B D : ℝ → ℝ}

def variationProbe (s : Finset (Fin n)) (α T η : ℝ) (c ξ : Fin n → ℝ)
    (B : ℝ → ℝ) (u : ℝ → Fin n → ℝ) (t : ℝ) :=
  B t + ∑ i ∈ s, variationTerm α T η (c i) (ξ i) (fun z => u z i) t

theorem variation_probe_test (ha : 1 < α)
    (hm : IsLocalMin (variationProbe s α T η c ξ B u) 0)
    (hu : ∀ᶠ t in 𝓝 (0:ℝ), ∀ i ∈ s, 0 < u t i ∧ HasDerivAt (fun z => u z i) (w t i) t)
    (hw : ∀ i ∈ s, ContinuousAt (fun z => w z i) 0)
    (hc : ∀ i ∈ s, c i = η + T * (u 0 i)^(α-1))
    (hD : ∀ᶠ t in 𝓝 (0:ℝ), HasDerivAt B (D t) t)
    (hH : HasDerivAt D H 0) :
    0 ≤ H + ∑ i ∈ s, (T*(α-1)*(u 0 i)^(α-1-1)*(w 0 i)^2 - 2*ξ i*w 0 i) := by
  let A := fun i t => variationRate α T η (c i) (ξ i) (fun z => u z i) (fun z => w z i) t
  have hi (i : Fin n) (h : i ∈ s) : HasDerivAt (A i)
      (T*(α-1)*(u 0 i)^(α-1-1)*(w 0 i)^2 - 2*ξ i*w 0 i) 0 :=
    variationRate_derivative (u := fun z => u z i) (w := fun z => w z i)
      (hu.self_of_nhds i h).1 (hu.self_of_nhds i h).2 (hw i h) (hc i h)
  apply variation_nonneg hm _ (hH.add (HasDerivAt.sum (A := A) hi))
  filter_upwards [hu,hD] with t ht hD'
  exact hD'.add (HasDerivAt.sum
    (A := fun i => variationTerm α T η (c i) (ξ i) (fun z => u z i))
    (fun i h => variationTerm_derivative (u := fun z => u z i) (w := fun z => w z i)
      T η (c i) (ξ i) ha (ht i h).1 (ht i h).2))

theorem variation_diagonal {L : Fin n → ℝ} (hl : ∀ i ∈ s, 0 < L i)
    (hH : H ≤ ∑ i ∈ s, L i * (w 0 i/L i)^2)
    (ht : 0 ≤ H + ∑ i ∈ s, (T*(α-1)*(u 0 i)^(α-1-1)*(w 0 i)^2 - 2*(w 0 i/L i)*w 0 i)) :
    0 ≤ ∑ i ∈ s, (T*(α-1)*(u 0 i)^(α-1-1) - 1/L i)*(w 0 i)^2 := by
  apply le_trans ht
  apply le_trans (add_le_add_right hH _)
  rw [← Finset.sum_add_distrib]
  apply Finset.sum_le_sum
  intro i hi
  have hl' := hl i hi
  exact le_of_eq (by field_simp; ring)

end Selection
