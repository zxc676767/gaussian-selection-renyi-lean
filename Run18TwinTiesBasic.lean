import Run18StartSupportResult

/-! Every pair of minimizing support sizes lies above the same positive entropy floor. -/
noncomputable section
open Real Set Filter
open scoped Topology
namespace Selection

variable {n k l m : ℕ} {α h u d : ℝ}

variable {x y a b : ℝ} {f g : ℝ → ℝ} {i j r : ℕ}
variable [NeZero n]

theorem twinties18_win (ha : 1 < α) (hi : i ∈ Orbit11Supports false n α h) :
    List12Win n α h i :=
  (list12_win_iff ha).mpr ((orbit11_supports_iff ha).mp hi)

theorem twinties18_bounds (ha : 1 < α) (hh : 0 < h) (hi : i ∈ Orbit11Supports false n α h) :
    2 ≤ i ∧ i ≤ n ∧ h ≤ log i := by
  have hs := (twinties18_win ha hi).1
  have hv : h ≤ log i := hs.2.2.elim (fun e => e.le) (fun e => e.2.le)
  have h₁ := hs.1
  have hi' : 1 < (i:ℝ) := (Real.log_pos_iff (by positivity)).mp (hh.trans_le hv)
  exact ⟨by exact_mod_cast hi',hs.2.1,hv⟩

theorem twinties18_floor (ha : 1 < α) (hh : 0 < h) (hij : i < j)
    (hi : i ∈ Orbit11Supports false n α h) (hj : j ∈ Orbit11Supports false n α h) :
    startband18H n α ≤ h := by
  have h₁ := (twinties18_bounds ha hh hi).1
  have h₂ := (twinties18_bounds ha hh hj).2.1
  by_contra! hlow
  have he := (startsupport18_result (n:=n) (by omega) le_rfl ha le_rfl ⟨hh,hlow⟩).2.2.1
  rw [he,mem_singleton_iff] at hj
  omega

end Selection
