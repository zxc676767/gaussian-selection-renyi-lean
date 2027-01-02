import Run18RootDirectFunction
import Run18RootIntegralResult

/-! The integral supplies the exact number of angular roots before extraction and hence a sufficient stopping depth. -/
noncomputable section
open Real Set Filter
open scoped Topology
namespace Selection

variable {n k l m : ℕ} {α h u d : ℝ}

variable {upper : Bool}

def rootdirect18Count (k l m : ℕ) (α h : ℝ) :=
  rootintegral18Count (rootdirect18F k l m α h) 0 1

theorem rootdirect18_finite (ha : 1 < α) (hr : Orbit11Row upper k l m)
    (hk : 0 < k) (hl : 0 < l) (hm : 0 < m)
    (lo : log k < h) (hi : h < log ((k:ℝ)+l+m)) :
    (rootdepth18Set (rootdirect18F k l m α h) 0 1).Finite := by
  rw [rootdirect18_set ha hk hl hm lo hi]
  exact rootfin18_result ha hr h

theorem rootdirect18_count (ha : 1 < α) (hr : Orbit11Row upper k l m)
    (hk : 0 < k) (hl : 0 < l) (hm : 0 < m)
    (lo : log k < h) (hi : h < log ((k:ℝ)+l+m)) :
    rootdirect18Count k l m α h = {u : ℝ | Orbit11Root k l m α h u}.ncard := by
  rw [← rootdirect18_set ha hk hl hm lo hi]
  exact (rootintegral18_result (rootdirect18_cont ha hk hm lo hi) le_rfl le_rfl
    zero_lt_one (rootdirect18_finite ha hr hk hl hm lo hi)).2.2

theorem rootdirect18_bound (ha : 1 < α) (hr : Orbit11Row upper k l m)
    (hk : 0 < k) (hl : 0 < l) (hm : 0 < m)
    (lo : log k < h) (hi : h < log ((k:ℝ)+l+m)) :
    rootlist18Depth k l m α h ≤ rootdirect18Count k l m α h := by
  rw [rootdirect18_count ha hr hk hl hm lo hi]
  exact rootlist18_bound ha hr hk hl hm lo hi

end Selection
