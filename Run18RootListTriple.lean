import Run18RootListResidual
import Run18RootDepthResult

/-! The first equality of adjacent counts gives the least complete depth for each admissible triple, including the empty list. -/
noncomputable section
open Real Set Filter
open scoped Topology
namespace Selection

variable {n k l m : ℕ} {α h u d : ℝ}

variable {upper : Bool}

def rootlist18Depth (k l m : ℕ) (α h : ℝ) :=
  rootdepth18First (orbit11Residual k l m α h) 0 1

theorem rootlist18_triple (ha : 1 < α) (hr : Orbit11Row upper k l m)
    (hk : 0 < k) (hl : 0 < l) (hm : 0 < m)
    (lo : log k < h) (hi : h < log ((k:ℝ)+l+m)) (j : ℕ) :
    rootlist18Depth k l m α h ≤ j ↔
      ∀ u, u ∈ orbit11Hits (orbit11Residual k l m α h) j 0 1 ↔ Orbit11Root k l m α h u := by
  have hf := rootlist18_finite ha hr hk hl hm lo hi
  have hc := orbit11_residual_cont hk hm ha lo hi
  rw [rootlist18Depth,rootdepth18_result hc le_rfl le_rfl hf]
  have he := rootlist18_residual (α := α) hk hl hm lo hi
  exact forall_congr' fun t => iff_congr Iff.rfl (Set.ext_iff.mp he t)

theorem rootlist18_bound (ha : 1 < α) (hr : Orbit11Row upper k l m)
    (hk : 0 < k) (hl : 0 < l) (hm : 0 < m)
    (lo : log k < h) (hi : h < log ((k:ℝ)+l+m)) :
    rootlist18Depth k l m α h ≤ {u : ℝ | Orbit11Root k l m α h u}.ncard := by
  rw [← rootlist18_residual (α := α) hk hl hm lo hi]
  exact (rootdepth18_first (orbit11_residual_cont hk hm ha lo hi) le_rfl le_rfl
    (rootlist18_finite ha hr hk hl hm lo hi)).2

end Selection
