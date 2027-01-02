import Run18OrderPeakSort
import Run18OrderPeakSpread

/-! Strict comparison on the one-leader side of the bounds of Sakai and Iwata, Theorem 2 (arXiv 1605.00019), for orders above one. Laws with zero coordinates are allowed as competitors. -/
noncomputable section
open Real Set Filter
open scoped Topology
namespace Selection

variable {n k l : ℕ} {p q : Fin n → ℝ} {a b c d x y u v s t h z w : ℝ}
variable {ι : Type*} {F : Filter ι} {f g : ι → ℝ}

theorem ordpeak18_result {p q : Fin (n+1) → ℝ} (ha : 1 < a)
    (hp : Law p) (hq : Law q) (he : entropy a p = entropy a q)
    (H : ¬TwoPattern p 1 n) (K : TwoPattern q 1 n) :
    (∀ v ∈ Ioo 1 a, entropy v p < entropy v q) ∧
      ∀ v > a, entropy v q < entropy v p := by
  have hf (v : ℝ) : entropy v (orbit12Sort p) = entropy v p := entropy_permute v p (Tuple.sort (-p))
  have hg (v : ℝ) : entropy v (orbit12Sort q) = entropy v q := entropy_permute v q (Tuple.sort (-q))
  have e := (hf a).trans (he.trans (hg a).symm)
  obtain ⟨b,hb⟩ := ordpeak18_flat (orbit12_sorted q) (K.perm (Tuple.sort (-q)))
  have ht := ordpeak18_spread ha (law_permute hp (Tuple.sort (-p)))
    (law_permute hq (Tuple.sort (-q)))
    (orbit12_sorted p) hb e (ordpeak18_ne H K)
  constructor
  · intro v hv
    rw [← hf,← hg]
    exact lt_of_not_ge fun h => (ht.orders hv.1 hv.2 h).ne e.symm
  intro v hv
  rw [← hf,← hg]
  exact ht.orders ha hv e.ge

end Selection
