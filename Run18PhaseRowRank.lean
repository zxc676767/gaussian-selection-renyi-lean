import Run18PhaseRowCore

/-! Each admissible Gaussian angle obtained from the tail integral has its exact descending rank among the original stationary triples. -/
noncomputable section
open Real Set Filter
open scoped Topology
namespace Selection

variable {n k l m : ℕ} {α h u d : ℝ}

variable {upper : Bool}

variable {j i : ℕ}

theorem phaserow18_rank (ha : 1 < α) (hr : Orbit11Row upper k l m)
    (hk : 0 < k) (hl : 0 < l) (hm : 0 < m)
    (lo : log k < h) (hi : h < log ((k:ℝ)+l+m))
    (hj : j < rootdirect18Count k l m α h) :
    Orbit11Root k l m α h (phaserow18U k l m α h (j+1)) ∧
    {t : ℝ | Orbit11Root k l m α h t ∧ phaserow18U k l m α h (j+1) < t}.ncard = j := by
  obtain ⟨G,he,_,h₁,hf,_,hz,hs,hn⟩ := phaserow18_core ha hr hk hl hm lo hi
  rw [phaserow18U,← phaserow18_at he]
  rw [← hn] at hj
  obtain ⟨hx,hi',_⟩ := phaserank18_result hf h₁ hs hj
  let x := phaserank18At G (j+1)
  have ht : rootdepth18Set G x 1 = {t : ℝ | Orbit11Root k l m α h t ∧ x < t} := by
    ext t
    change t ∈ rootdepth18Set G x 1 ↔
      t ∈ {t : ℝ | Orbit11Root k l m α h t} ∧ x < t
    rw [← hz]
    exact ⟨fun e => ⟨⟨⟨hx.1.1.trans e.1.1,e.1.2⟩,e.2⟩,e.1.1⟩,
      fun e => ⟨⟨e.2,e.1.1.2⟩,e.1.2⟩⟩
  rw [hz] at hx
  rw [← ht]
  exact ⟨hx,hi'⟩

theorem phaserow18_strict (ha : 1 < α) (hr : Orbit11Row upper k l m)
    (hk : 0 < k) (hl : 0 < l) (hm : 0 < m)
    (lo : log k < h) (hi : h < log ((k:ℝ)+l+m))
    (hij : i < j) (hj : j < rootdirect18Count k l m α h) :
    phaserow18U k l m α h (j+1) < phaserow18U k l m α h (i+1) := by
  obtain ⟨G,he,_,h₁,hf,_,_,hs,hn⟩ := phaserow18_core ha hr hk hl hm lo hi
  rw [phaserow18U,phaserow18U,← phaserow18_at he,← phaserow18_at he]
  exact phaserank18_strict hf h₁ hs hij (by rwa [hn])

end Selection
