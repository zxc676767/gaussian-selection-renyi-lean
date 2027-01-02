import Run18ContinuityUniform
import Tail18Effective

/-! Small positive order gaps at a fixed entropy in a fixed band. -/
noncomputable section
open Real Set Filter
open scoped Topology
namespace Selection


variable {n j : ℕ} {h : ℝ}

theorem continuity18_gap :
    Tendsto (fun a : ℝ => a-1) (𝓝[>] 1) (𝓝 0) := by
  have h : Tendsto (fun a : ℝ => a) (𝓝[>] 1) (𝓝 1) := nhdsWithin_le_nhds
  simpa only [sub_self] using h.sub_const 1

theorem continuity18_window (n : ℕ) (hh : log j < h) :
    ∀ᶠ a : ℝ in 𝓝[>] 1, 1 < a ∧ (a-1)*n ≤ 1/2000 ∧
      log j + 1687500*(a-1)^2 ≤ h := by
  have ha := continuity18_gap.mul_const (n:ℝ)
  have hb := ((continuity18_gap.pow 2).const_mul 1687500).const_add (log j)
  rw [zero_mul] at ha
  rw [zero_pow (by decide : 2 ≠ 0),mul_zero,add_zero] at hb
  filter_upwards [self_mem_nhdsWithin,ha.eventually (gt_mem_nhds (by norm_num :
    (0:ℝ) < 1/2000)),hb.eventually (gt_mem_nhds hh)] with a h1 h2 h3
  exact ⟨h1,le_of_lt h2,le_of_lt h3⟩

theorem continuity18_band [NeZero n] (hj : 0 < j) (hn : j+1 < n)
    (hh : h ∈ Ioc (log j) (log ((j:ℝ)+1))) :
    ∀ᶠ a : ℝ in 𝓝[>] 1, ∀ p : Fin n → ℝ, Orbit11Opt true a h p →
      ∃ x y z, Orbit11Levels p j 1 (n-j-1) x y z ∧
        z < exp (-(1/(25*(a-1))))/n ∧ exp (-(1/(25*(a-1))))/n ≤ y := by
  filter_upwards [continuity18_window n hh.1] with a ha p hp
  exact tail18_maximum ha.1 hj hn ha.2.1 ha.2.2 hh.2 hp

end Selection
