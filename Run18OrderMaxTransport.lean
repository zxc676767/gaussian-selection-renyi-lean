import Run18OrderPeakResult
import Run18TailFlatOrbit
import GaussianExtrema

/-! A full one-leader maximizer transports along the same fixed law to every higher order. At the higher order it excludes every other shape. -/
noncomputable section
open Real Set Filter
open scoped Topology
namespace Selection

variable {ι : Type*} {F : Filter ι} {b : ι → ℝ} {u h x t y m s : ℝ}

variable {n : ℕ} {p : Fin (n+1) → ℝ} {j : Fin (n+1)}

variable {r g f : ι → ℝ} {N : ι → ℕ}

variable {a ε : ℝ} {l : ℕ}

variable {q : Fin (n+1) → ℝ}

theorem ordmax18_transport (ha : 1 < a) (hu : a < u) (H : TwoPattern q 1 n)
    (hq : Orbit11Opt true a (entropy a q) q)
    (hp : Orbit11Opt true u (entropy u q) p) : TwoPattern p 1 n := by
  by_contra hn
  have h := (ordpeak18_result (ha.trans hu) hp.1 hq.1 hp.2.1 hn H).1 a ⟨ha,hu⟩
  have hw := gaussian_max_strict ha hp.1 hq.1 h hq.2.2
  have hm : IsMaxOn gaussianWidth {r | Law r ∧ entropy u r = entropy u q} p := hp.2.2
  exact hw.not_le (isMaxOn_iff.mp hm q ⟨hq.1,rfl⟩)

theorem ordmax18_perm (hp : Orbit11Opt true a h p) (σ : Equiv.Perm (Fin (n+1))) :
    Orbit11Opt true a h (p ∘ σ) := by
  refine ⟨law_permute hp.1 σ,(entropy_permute a p σ).trans hp.2.1,?_⟩
  have hm : IsMaxOn gaussianWidth {r | Law r ∧ entropy a r = h} p := hp.2.2
  exact isMaxOn_iff.mpr fun r hr => (isMaxOn_iff.mp hm r hr).trans_eq
    (gaussianWidth_perm p σ).symm

end Selection
