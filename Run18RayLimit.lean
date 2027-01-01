import Run18RayExact
import Run18RayLower
import Run18RayBounds

/-! Per-dimension threshold and large dimension limit. This
convergence does not identify the leading constant on the K scale. -/
noncomputable section
open Real Set Filter
open scoped Topology
namespace Selection


variable {n : ℕ} [NeZero n]

theorem ray18_phase (hn : 2 < n) :
    1 < ray18Tau n ∧ ray18Tau n ≤ triadOrder ∧ Ray18All n (ray18Tau n) ∧
    (∀ a : ℝ, 1 < a → (Ray18All n a ↔ ray18Tau n ≤ a)) ∧
    ∀ a : ℝ, ray18Tau n < a → ∀ h ∈ Ioo 0 (log n), Peak18Exact n a h := by
  have hp := ray18_positive hn
  have hd : 1 < n := by omega
  exact ⟨hp,(ray18_bounds n).2,ray18_closed hd hp le_rfl,fun _ ha => ray18_iff hd ha,
    fun _ ht _ hh => ray18_exact ht hh⟩

theorem ray18_rate (hn : 1 < n) :
    ray18Tau n ≤ 1+√(0.92 / log n) := by
  have hp : 0 < log (n:ℝ) := log_pos (by exact_mod_cast hn)
  have hr : 0 < (0.92:ℝ)/log n := by positivity
  apply ray18_high hn (lt_add_of_pos_right 1 (sqrt_pos_of_pos hr))
  rw [add_sub_cancel_left,sq_sqrt hr.le,div_mul_cancel₀ _ hp.ne']

theorem ray18_limit :
    Tendsto (fun j : ℕ => ray18Tau (j+3)) atTop (𝓝 1) := by
  have hu : Tendsto (fun j : ℕ => log (↑(j+3) : ℝ)) atTop atTop :=
    tendsto_log_atTop.comp (tendsto_natCast_atTop_atTop.comp (tendsto_add_atTop_nat 3))
  have hv : Tendsto (fun j : ℕ => 1+√(0.92/log (↑(j+3) : ℝ))) atTop (𝓝 1) := by
    have hd := ((tendsto_const_nhds (x := (0.92:ℝ))).div_atTop hu).sqrt
    simpa using hd.const_add 1
  exact tendsto_of_tendsto_of_tendsto_of_le_of_le tendsto_const_nhds hv
    (fun j => (ray18_bounds (j+3)).1) (fun _ => ray18_rate (by omega))

end Selection
