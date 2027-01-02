import Run18PhaseAbsWeight

/-! Absolute convergence of the entire family is equivalent to that of the single constant test. -/
noncomputable section
open Real Set Filter
open scoped Topology
namespace Selection

variable {n k l m : ℕ} {α h u d : ℝ}

variable {F G W g : ℝ → ℝ} {a b x z : ℝ} {upper : Bool}
open MeasureTheory

theorem phaseabs18_one (k l m : ℕ) (α h : ℝ) :
    phasemoment18K k l m α h (fun _ => 1) = phasearc18R (phasechart18F k l m α h) := by
  ext t
  simp [phasemoment18K,phasemoment18Weight]

theorem phaseabs18_iff (ha : 1 < α) (hk : 0 < k) (hl : 0 < l) (hm : 0 < m)
    (lo : log k < h) (hi : h < log ((k:ℝ)+l+m)) :
    IntervalIntegrable (phasearc18R (phasechart18F k l m α h)) volume 0 1 ↔
      ∀ g : ℝ → ℝ, ContDiff ℝ 1 g →
        IntervalIntegrable (phasemoment18K k l m α h g) volume 0 1 := by
  constructor
  · intro hR g hg
    obtain ⟨W,he,_,_,hc⟩ := phasevar18_extend ha hk hl hm lo hi
    exact (phaseabs18_mul he hc hg.continuous hR).sub (phaseabs18_weight ha hk hl hm lo hi hg)
  intro ht
  rw [← phaseabs18_one]
  exact ht _ contDiff_const

theorem phaseabs18_high (ha : 1 < α) (hr : Orbit11Row upper k l m)
    (hk : 0 < k) (hl : 0 < l) (hm : 0 < m)
    (lo : log k < h) (hi : h < log ((k:ℝ)+l+m)) (hh : log ↑(k+l : ℕ) < h) :
    IntervalIntegrable (phasearc18R (phasechart18F k l m α h)) volume 0 1 :=
  (phaseabs18_iff ha hk hl hm lo hi).mpr fun _ hg =>
    (phasemoment18_result ha hr hk hl hm lo hi hh hg).1

end Selection
