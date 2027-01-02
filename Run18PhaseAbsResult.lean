import Run18PhaseAbsReduce

/-! An exact equivalence. The only absolute convergence issue for the whole family of identities is the scalar phase density at low entropy. -/
noncomputable section
open Real Set Filter
open scoped Topology
namespace Selection

variable {n k l m : ℕ} {α h u d : ℝ}

variable {F G W g : ℝ → ℝ} {a b x z : ℝ} {upper : Bool}
open MeasureTheory

def PhaseAbs18Row (k l m : ℕ) (α h : ℝ) : Prop :=
  (IntervalIntegrable (phasearc18R (scaletable18F k l m α h)) volume 0 1 ∧
    (∫ t in (0:ℝ)..1, phasearc18R (scaletable18F k l m α h) t) - 1 =
      ({u : ℝ | Orbit11Root k l m α h u}.ncard : ℝ)) ∧
  ∀ g : ℝ → ℝ, ContDiff ℝ 1 g →
    IntervalIntegrable (phasemoment18K k l m α h g) volume 0 1 ∧
    phasetrace18T k l m α h g 0 =
      ∑ t ∈ rootdirect18Row k l m α h, g (orbit11Track k l m α h t)

theorem phaseabs18_result (ha : 1 < α) (hr : Orbit11Row upper k l m)
    (hk : 0 < k) (hl : 0 < l) (hm : 0 < m)
    (lo : log k < h) (hi : h < log ((k:ℝ)+l+m)) :
    PhaseAbs18Row k l m α h ↔
      (h ≤ log ↑(k+l : ℕ) →
        IntervalIntegrable (phasearc18R (phasechart18F k l m α h)) volume 0 1) := by
  constructor
  · intro hR _
    exact (phaseabs18_iff ha hk hl hm lo hi).mpr (fun g hg => (hR.2 g hg).1)
  intro hR
  have hc : IntervalIntegrable (phasearc18R (phasechart18F k l m α h)) volume 0 1 := by
    rcases lt_or_ge (log ↑(k+l : ℕ)) h with hh|hh
    · exact phaseabs18_high ha hr hk hl hm lo hi hh
    exact hR hh
  have hs : IntervalIntegrable (phasearc18R (scaletable18F k l m α h)) volume 0 1 := by
    rw [intervalIntegrable_iff_integrableOn_Ioo_of_le zero_le_one] at hc ⊢
    exact hc.congr_fun (phaserow18_kernel (scaletable18_f ha hk hm lo hi).symm) measurableSet_Ioo
  refine ⟨⟨hs,tendsto_nhds_unique ((phaselimit18_primitive hs).sub_const 1)
    (phaselimit18_result ha hr hk hl hm lo hi).2⟩,?_⟩
  intro g hg
  have hK := (phaseabs18_iff ha hk hl hm lo hi).mp hc g hg
  refine ⟨hK,?_⟩
  have ht : Tendsto (phasetrace18T k l m α h g) (𝓝[>] 0)
      (𝓝 (phasetrace18T k l m α h g 0)) := (phaselimit18_primitive hK).sub_const _
  exact tendsto_nhds_unique ht (phasetrace18_limit ha hr hk hl hm lo hi hg)

end Selection
