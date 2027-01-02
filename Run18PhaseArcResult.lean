import Run18PhaseArcJump
import Run18PhaseArcSmooth

/-! One-sided smooth representatives of the phase, with explicit traces on both sides. -/
noncomputable section
open Real Set Filter
open scoped Topology
namespace Selection

variable {n k l m : ℕ} {α h u d : ℝ}

variable {F g : ℝ → ℝ} {a b c x : ℝ}

def phasearc18Start (F : ℝ → ℝ) (a : ℝ) :=
  if F a = 0 then (1/2 : ℝ) else phasearc18Theta F a

def phasearc18End (F : ℝ → ℝ) (a : ℝ) :=
  if F a = 0 then -(1/2 : ℝ) else phasearc18Theta F a

theorem phasearc18_result (ha : AnalyticAt ℝ F a) (hn : ¬ ∀ᶠ x in 𝓝 a, F x = 0) :
    ∃ L R : ℝ → ℝ, ContDiffAt ℝ 1 L a ∧ ContDiffAt ℝ 1 R a ∧
      (phasearc18Theta F =ᶠ[𝓝[<] a] L) ∧ (phasearc18Theta F =ᶠ[𝓝[>] a] R) ∧
      L a = phasearc18End F a ∧ R a = phasearc18Start F a := by
  by_cases hz : F a = 0
  · obtain ⟨q,hq,hl,hr⟩ := phasearc18_jump ha hz hn
    refine ⟨_,_,contDiffAt_const.add (phasearc18_rem hq),
      contDiffAt_const.add (phasearc18_rem hq),hl,hr,?_⟩
    simp [phasearc18End,phasearc18Start,hz,phasearc18_zero]
  have ht := phasearc18_smooth ha hz
  exact ⟨_,_,ht,ht,EventuallyEq.rfl,EventuallyEq.rfl,by
    simp [phasearc18End,phasearc18Start,hz]⟩

end Selection
