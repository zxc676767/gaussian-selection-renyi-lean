import Run18PhaseRowRank
import Run18PhaseRowCount
import Run18RootDirectResult

/-! For either extremum, the phase thresholds generate exactly the full set of Gaussian stationary triples on each admissible row. -/
noncomputable section
open Real Set Filter
open scoped Topology
namespace Selection

variable {n k l m : ℕ} {α h u d : ℝ}

variable {upper : Bool}

def phaserow18List (k l m : ℕ) (α h : ℝ) :=
  (Finset.range (rootdirect18Count k l m α h)).image
    (fun j => phaserow18U k l m α h (j+1))

theorem phaserow18_result (ha : 1 < α) (hr : Orbit11Row upper k l m)
    (hk : 0 < k) (hl : 0 < l) (hm : 0 < m)
    (lo : log k < h) (hi : h < log ((k:ℝ)+l+m)) :
    phaserow18List k l m α h = rootdirect18Row k l m α h := by
  have hf := rootfin18_result ha hr h
  have hz : rootdirect18Row k l m α h = hf.toFinset := by
    ext t
    rw [hf.mem_toFinset,rootdirect18_triple ha hr hk hl hm lo hi]
    rfl
  rw [hz,phaserow18List]
  apply Finset.eq_of_subset_of_card_le
  · intro t ht
    obtain ⟨j,hj,rfl⟩ := Finset.mem_image.mp ht
    exact hf.mem_toFinset.mpr (phaserow18_rank ha hr hk hl hm lo hi (Finset.mem_range.mp hj)).1
  rw [Finset.card_image_of_injOn,Finset.card_range,rootdirect18_count ha hr hk hl hm lo hi,
    Set.ncard_eq_toFinset_card _ hf]
  intro i h₁ j h₂ he
  rcases lt_trichotomy i j with hij|hij|hij
  · exact ((phaserow18_strict ha hr hk hl hm lo hi hij (Finset.mem_range.mp h₂)).ne he.symm).elim
  · exact hij
  exact ((phaserow18_strict ha hr hk hl hm lo hi hij (Finset.mem_range.mp h₁)).ne he).elim

end Selection
