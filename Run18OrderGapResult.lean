import Run18OrderGapPowers
import Run18OrderGapEntropy

/-! At a common Rényi entropy, the smaller follower count gives lower entropy at all smaller orders above one and higher entropy at all larger orders. -/
noncomputable section
open Real Set Filter
open scoped Topology
namespace Selection

variable {n k l : ℕ} {p q : Fin n → ℝ} {a b c d x y u v s t h z w : ℝ}
variable {ι : Type*} {F : Filter ι} {f g : ι → ℝ}

theorem ordgap18_result (hk : 0 < k) (hl : k < l) (hu : 0 < u)
    (hp : Law p) (hq : Law q) (he : entropy (1+u) p = entropy (1+u) q)
    (H : TwoPattern p 1 k) (K : TwoPattern q 1 l) :
    (∀ v ∈ Ioo 0 u, entropy (1+v) p < entropy (1+v) q) ∧
    ∀ v > u, entropy (1+v) q < entropy (1+v) p := by
  obtain ⟨c,s,hp'⟩ := H
  obtain ⟨d,t,hq'⟩ := K
  exact ⟨fun _ hv => (ordgap18_entropy hv.1 hq hp).mp
    (ordgap18_low hk hl hv.1 hv.2 hp hq he hp' hq'),
    fun _ hv => (ordgap18_entropy (hu.trans hv) hp hq).mp
      (ordgap18_high hk hl hu hv hp hq he hp' hq')⟩

end Selection
