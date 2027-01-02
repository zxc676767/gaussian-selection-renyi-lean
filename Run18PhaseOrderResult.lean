import Run18PhaseOrderSegments

/-! The residual determines strict monotonicity on every interval where its sign is constant and nonzero. The initial increasing interval at low entropy is explicit. -/
noncomputable section
open Real Set Filter
open scoped Topology
namespace Selection

variable {n k l m : ℕ} {α h u d : ℝ}

variable {x y a b c v e K L M A B C β : ℝ}
variable {F G : ℝ → ℝ} {upper : Bool}
open MeasureTheory

theorem phaseorder18_result (ha : 1 < α) (hk : 0 < k) (hl : 0 < l) (hm : 0 < m)
    (lo : log k < h) (hi : h < log ((k:ℝ)+l+m)) :
    (∀ s : Set ℝ, OrdConnected s → s ⊆ Ioo 0 1 →
      ((∀ t ∈ s, 0 < rootdirect18F k l m α h t) → StrictMonoOn (orbit11Track k l m α h) s) ∧
      ((∀ t ∈ s, rootdirect18F k l m α h t < 0) → StrictAntiOn (orbit11Track k l m α h) s)) ∧
    (h ≤ log ↑(k+l : ℕ) →
      StrictMonoOn (orbit11Track k l m α h) (Ioo 0 (phaselow18Cut α (k+l+m)))) := by
  have hseg (s : Set ℝ) (hc : OrdConnected s) (hs : s ⊆ Ioo 0 1) :
      ((∀ t ∈ s, 0 < rootdirect18F k l m α h t) → StrictMonoOn (orbit11Track k l m α h) s) ∧
      ((∀ t ∈ s, rootdirect18F k l m α h t < 0) → StrictAntiOn (orbit11Track k l m α h) s) := by
    constructor
    · intro hp a ha' b hb' hab
      apply (phaseorder18_segments ha hk hl hm lo hi (hs ha').1 (hs hb').2 hab).1
      exact fun t ht => hp t (hc.out ha' hb' ⟨ht.1,ht.2.le⟩)
    intro hn a ha' b hb' hab
    apply (phaseorder18_segments ha hk hl hm lo hi (hs ha').1 (hs hb').2 hab).2
    exact fun t ht => hn t (hc.out ha' hb' ⟨ht.1.le,ht.2⟩)
  refine ⟨hseg,?_⟩
  intro hh
  have hs : Ioo 0 (phaselow18Cut α (k+l+m)) ⊆ Ioo 0 1 := by
    intro t ht
    have ht' : t < 1/8 := (lt_min_iff.mp ht.2).1
    exact ⟨ht.1,by linarith only [ht']⟩
  apply (hseg _ ordConnected_Ioo hs).1
  intro t ht
  obtain ⟨hg,hp⟩ := phaselow18_result ha hk hl hm lo hi hh ht
  exact (mul_pos (mul_pos (by norm_num) ht.1) hg).trans hp

end Selection
