import Mathlib.Analysis.Calculus.ContDiff.Basic
import Mathlib.Tactic

/-! Glue one-sided representatives to an interior function on an interval. -/
noncomputable section
open Real Set Filter
open scoped Topology
namespace Selection

variable {n k l m : ℕ} {α h u d : ℝ}

variable {F g : ℝ → ℝ} {a b c x : ℝ}

def phasecell18Patch (a b : ℝ) (L M R : ℝ → ℝ) (x : ℝ) :=
  if x ≤ a then L x else if b ≤ x then R x else M x

variable {L M R : ℝ → ℝ}

theorem phasecell18_left (hab : a < b) (he : M =ᶠ[𝓝[>] a] L) (R : ℝ → ℝ) :
    phasecell18Patch a b L M R =ᶠ[𝓝 a] L := by
  filter_upwards [gt_mem_nhds hab,eventually_nhdsWithin_iff.mp he] with x hx he'
  by_cases h : x ≤ a
  · simp [phasecell18Patch,h]
  rw [phasecell18Patch,if_neg h,if_neg (not_le.mpr hx)]
  exact he' (lt_of_not_ge h)

theorem phasecell18_right (hab : a < b) (he : M =ᶠ[𝓝[<] b] R) (L : ℝ → ℝ) :
    phasecell18Patch a b L M R =ᶠ[𝓝 b] R := by
  filter_upwards [lt_mem_nhds hab,eventually_nhdsWithin_iff.mp he] with x hx he'
  rw [phasecell18Patch,if_neg (not_le.mpr hx)]
  split
  · rfl
  next h => exact he' (lt_of_not_ge h)

theorem phasecell18_mid (hx : x ∈ Ioo a b) (L M R : ℝ → ℝ) :
    phasecell18Patch a b L M R =ᶠ[𝓝 x] M := by
  filter_upwards [Ioo_mem_nhds hx.1 hx.2] with t ht
  rw [phasecell18Patch,if_neg (not_le.mpr ht.1),if_neg (not_le.mpr ht.2)]

end Selection
