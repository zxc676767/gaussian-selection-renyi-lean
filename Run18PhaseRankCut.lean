import Run18PhaseRankTail
import Orbit11Extract

/-! Thresholds of the integral and of the integer tail count agree even at a zero. -/
noncomputable section
open Real Set Filter
open scoped Topology
namespace Selection

variable {n k l m : ℕ} {α h u d : ℝ}

variable {F g : ℝ → ℝ} {a b c x : ℝ}

variable {j : ℕ} {y : ℝ}

def phaserank18At (F : ℝ → ℝ) (j : ℕ) :=
  orbit11Length fun t => (j : ℝ) < phaserank18C F t

theorem phaserank18_cut (hf : AnalyticOnNhd ℝ F (Ioc 0 1)) (hr : F 1 = 0)
    (hs : (rootdepth18Set F 0 1).Finite) (hx : x ∈ Ioo (0:ℝ) 1) (j : ℕ) :
    (j : ℝ) < phaserank18C F x ↔ j ≤ (rootdepth18Set F x 1).ncard := by
  rw [phaserank18_tail hf hr hs hx]
  obtain ⟨hl,hu⟩ := phaserank18_bounds F x
  constructor
  · intro h
    by_contra! h'
    have ht : ((rootdepth18Set F x 1).ncard : ℝ) + 1 ≤ j := by
      exact_mod_cast Nat.succ_le_of_lt h'
    linarith
  intro h
  have ht : (j : ℝ) ≤ (rootdepth18Set F x 1).ncard := by exact_mod_cast h
  linarith

theorem phaserank18_lt (hs : (rootdepth18Set F 0 1).Finite)
    (hx : x ∈ rootdepth18Set F 0 1) (hy : 0 ≤ y) (h : y < x) :
    (rootdepth18Set F x 1).ncard < (rootdepth18Set F y 1).ncard := by
  refine Set.ncard_lt_ncard ⟨phaserank18_mono F h.le,?_⟩ (hs.subset (phaserank18_mono F hy))
  intro he
  have hm : x ∈ rootdepth18Set F y 1 := ⟨⟨h,hx.1.2⟩,hx.2⟩
  exact lt_irrefl x (he hm).1.1

end Selection
