import Mathlib.Analysis.Analytic.IsolatedZeros
import Mathlib.Analysis.Calculus.FDeriv.Analytic
import Mathlib.Tactic

/-! Near an analytic zero with nonzero germ, factor out a strictly positive integral power. -/
noncomputable section
open Real Set Filter
open scoped Topology
namespace Selection

variable {n k l m : ℕ} {α h u d : ℝ}

variable {F g : ℝ → ℝ} {a b c x : ℝ}

theorem phaselog18_factor (ha : AnalyticAt ℝ F a) (hz : F a = 0)
    (hn : ¬ ∀ᶠ x in 𝓝 a, F x = 0) :
    ∃ k : ℕ, ∃ G : ℝ → ℝ, AnalyticAt ℝ G a ∧ G a ≠ 0 ∧
      F =ᶠ[𝓝 a] (fun x => (x-a)^(k+1) * G x) := by
  obtain ⟨m,G,hG,hg,he⟩ := ha.exists_eventuallyEq_pow_smul_nonzero_iff.mpr hn
  simp only [smul_eq_mul] at he
  cases m with
  | zero =>
    have h : F a = (a-a)^0 * G a := he.self_of_nhds
    rw [hz,pow_zero,one_mul] at h
    exact (hg h.symm).elim
  | succ k => exact ⟨k,G,hG,hg,he⟩

end Selection
