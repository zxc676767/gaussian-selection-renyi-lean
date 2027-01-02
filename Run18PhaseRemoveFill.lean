import Run18PhaseRemoveLimit

/-! Filling finitely many removable discontinuities by exact punctured limits. -/
noncomputable section
open Real Set Filter
open scoped Topology
namespace Selection

variable {n k l m : ℕ} {α h u d : ℝ}

variable {F g W : ℝ → ℝ} {a x : ℝ} {upper : Bool}
open MeasureTheory

def phaseremove18Fill (F : ℝ → ℝ) (x : ℝ) := limUnder (𝓝[≠] x) F

theorem phaseremove18_eq (hf : ContinuousAt F a) : phaseremove18Fill F a = F a :=
  (hf.tendsto.mono_left (nhdsWithin_le_nhds (s:={a}ᶜ))).limUnder_eq

theorem phaseremove18_fill {S : Set ℝ} (hs : S.Finite)
    (hc : ∀ t ∈ Ioo (0:ℝ) 1, t ∉ S → ContinuousAt F t)
    (hr : ∀ t ∈ S, ∃ v, Tendsto F (𝓝[≠] t) (𝓝 v)) :
    ContinuousOn (phaseremove18Fill F) (Ioo 0 1) ∧
      ∀ t ∈ Ioo (0:ℝ) 1, t ∉ S → phaseremove18Fill F t = F t := by
  refine ⟨?_,fun t ht hn => phaseremove18_eq (hc t ht hn)⟩
  intro t ht
  have hlim : Tendsto F (𝓝[≠] t) (𝓝 (phaseremove18Fill F t)) := by
    by_cases hn : t ∈ S
    · obtain ⟨v,hv⟩ := hr t hn
      rw [phaseremove18Fill,hv.limUnder_eq]
      exact hv
    rw [phaseremove18_eq (hc t ht hn)]
    exact (hc t ht hn).continuousWithinAt
  apply ContinuousAt.continuousWithinAt
  apply continuousWithinAt_compl_self.mp
  apply hlim.congr'
  have hn : t ∈ (S \ {t})ᶜ := by simp
  filter_upwards [self_mem_nhdsWithin,
    mem_nhdsWithin_of_mem_nhds ((hs.diff (t:={t})).isClosed.isOpen_compl.mem_nhds hn),
    mem_nhdsWithin_of_mem_nhds (Ioo_mem_nhds ht.1 ht.2)] with y hy hs' ht'
  exact (phaseremove18_eq (hc y ht' (fun h => hs' ⟨h,hy⟩))).symm

end Selection
