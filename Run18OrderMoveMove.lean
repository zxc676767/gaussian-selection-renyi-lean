import Run18OrderMoveBase
import Run18OrderGapResult

/-! Transfer a sharp bound on the follower count by changing the order along a fixed candidate law. -/
noncomputable section
open Real Set Filter
open scoped Topology
namespace Selection

variable {n k l : ℕ} {p q : Fin n → ℝ} {a b c d x y u v s t h z w : ℝ}
variable {ι : Type*} {F : Filter ι} {f g : ι → ℝ}

theorem ordmove18_order [NeZero n] (hu : 0 < u) (hv : 0 < v)
    (he : entropy (1+u) p = h)
    (hp : Orbit11Opt false (1+v) (entropy (1+v) p) p)
    (hq : Orbit11Opt false (1+u) h q)
    (hk : 0 < k) (hl : 0 < l) (H : TwoPattern p 1 k) (K : TwoPattern q 1 l) :
    (v < u → l ≤ k) ∧ (u < v → k ≤ l) := by
  have ht := ordmove18_compare hv he hp hq
  have hh := he.trans hq.2.1.symm
  constructor
  · intro hs
    exact le_of_not_gt fun hkl =>
      ((ordgap18_result hk hkl hu hp.1 hq.1 hh H K).1 v ⟨hv,hs⟩).not_le ht
  intro hs
  exact le_of_not_gt fun hlk =>
    ((ordgap18_result hl hlk hu hq.1 hp.1 hh.symm K H).2 v hs).not_le ht

end Selection
