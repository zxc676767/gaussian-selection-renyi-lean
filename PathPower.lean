import RenyiLaw
import Mathlib.Analysis.SpecialFunctions.Pow.Deriv

/-! The power left for two adjustable coordinates along an affine
motion of all other coordinates. For an order greater than one the
real power rule applies at zero as well. -/
noncomputable section
open Real Filter Finset
open scoped Topology
namespace Selection

theorem path_power {n : ℕ} {p : Fin n → ℝ} {i j : Fin n}
    (_hp : Law p) (_hi : 0 < p i) (_hj : 0 < p j) (hne : i ≠ j)
    {α : ℝ} (ha : 1 < α) {d : Fin n → ℝ}
    (hd : ∑ k, (p k)^(α-1)*d k = 0) (_hz : ∀ k, p k = 0 → d k = 0) :
    let f := fun t : ℝ => (∑ k, (p k)^α) -
      ∑ k ∈ (Finset.univ.erase i).erase j, (p k+t*d k)^α
    ∃ g : ℝ → ℝ, f 0 = (p i)^α + (p j)^α ∧
      (∀ᶠ t in 𝓝 (0:ℝ), HasDerivAt f (g t) t) ∧ ContinuousAt g 0 ∧
      g 0 = α*(p i)^(α-1)*d i + α*(p j)^(α-1)*d j := by
  let s := (Finset.univ.erase i).erase j
  let D := fun (k : Fin n) (t : ℝ) => α*(p k+t*d k)^(α-1)*d k
  have hm : j ∈ Finset.univ.erase i := mem_erase.mpr ⟨hne.symm,mem_univ _⟩
  have hsum (a : Fin n → ℝ) : ∑ k, a k = a i + (a j + ∑ k ∈ s, a k) := by
    rw [← add_sum_erase _ a (mem_univ i), ← add_sum_erase _ a hm]
  have hD (k : Fin n) (t : ℝ) : HasDerivAt (fun u => (p k + u*d k)^α) (D k t) t := by
    convert (((hasDerivAt_id' t).mul_const (d k)).const_add (p k)).rpow_const
      (p := α) (Or.inr ha.le) using 1
    unfold D
    ring
  have hC (k : Fin n) : Continuous (D k) := by
    have h : Continuous (fun u : ℝ => p k + u*d k) :=
      continuous_const.add (continuous_id.mul continuous_const)
    exact (continuous_const.mul (h.rpow_const (fun _ => Or.inr (sub_nonneg.mpr ha.le)))).mul
      continuous_const
  refine ⟨fun t => -(∑ k ∈ s, D k t), ?_, ?_, ?_, ?_⟩
  · simp only [zero_mul,add_zero]
    rw [hsum (fun k => (p k)^α)]
    unfold s
    ring
  · apply Eventually.of_forall
    intro t
    exact (HasDerivAt.sum (u := s) (A := fun k u => (p k + u*d k)^α)
      (fun k _ => hD k t)).const_sub (∑ k, (p k)^α)
  · exact (continuous_finset_sum s (fun k _ => hC k)).neg.continuousAt
  have hzero : ∑ k, D k 0 = 0 := by
    simp only [D,zero_mul,add_zero,mul_assoc,← Finset.mul_sum,hd,mul_zero]
  rw [hsum (fun k => D k 0)] at hzero
  have he : -(∑ k ∈ s, D k 0) = D i 0 + D j 0 := by linarith
  simpa only [D,zero_mul,add_zero] using he

end Selection
