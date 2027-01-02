import Mathlib.Analysis.Calculus.FDeriv.Extend
import Mathlib.Analysis.Calculus.ContDiff.Basic
import Mathlib.Topology.Order.LeftRight
import Mathlib.Tactic

/-! A left-hand function joined to its limiting value on a closed ray. -/
noncomputable section
open Real Set Filter
open scoped Topology
namespace Selection

variable {n k l m : ℕ} {α h u d : ℝ}

variable {p q : ℝ → ℝ} {L t : ℝ}

def scaleglue18F (p : ℝ → ℝ) (L t : ℝ) := if t < 1 then p t else L

theorem scaleglue18_left (p : ℝ → ℝ) (L : ℝ) (ht : t < 1) :
    scaleglue18F p L =ᶠ[𝓝 t] p := by
  filter_upwards [gt_mem_nhds ht] with x hx
  exact if_pos hx

theorem scaleglue18_right (p : ℝ → ℝ) (L : ℝ) (ht : 1 < t) :
    scaleglue18F p L =ᶠ[𝓝 t] fun _ => L := by
  filter_upwards [lt_mem_nhds ht] with x hx
  exact if_neg (not_lt_of_ge (le_of_lt hx))

theorem scaleglue18_limit (hp : Tendsto p (𝓝[<] (1:ℝ)) (𝓝 L)) :
    Tendsto (scaleglue18F p L) (𝓝[<] (1:ℝ)) (𝓝 L) := by
  apply hp.congr'
  filter_upwards [self_mem_nhdsWithin] with x hx
  exact (if_pos hx).symm

theorem scaleglue18_cont (hp : Tendsto p (𝓝[<] (1:ℝ)) (𝓝 L)) :
    ContinuousAt (scaleglue18F p L) 1 := by
  rw [continuousAt_iff_continuous_left'_right',ContinuousWithinAt,ContinuousWithinAt,
    show scaleglue18F p L 1 = L from if_neg (lt_irrefl _)]
  refine ⟨scaleglue18_limit hp,tendsto_const_nhds.congr' ?_⟩
  filter_upwards [self_mem_nhdsWithin] with x hx
  exact (if_neg (not_lt_of_ge (le_of_lt hx))).symm

end Selection
