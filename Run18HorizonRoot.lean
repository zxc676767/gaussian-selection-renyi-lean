import Run18FloorHalf
import Run18BandTestGrowth

/-! The critical number is half the root used in the support analysis. -/
noncomputable section
open Real Set Filter
open scoped Topology
namespace Selection


variable {ι : Type*} {F : Filter ι} {b f g : ι → ℝ} {z : ℝ} {n : ℕ}

def horizon18Z := floor18Z/2

theorem horizon18_root : 1 < horizon18Z ∧ exp horizon18Z = 1+2*horizon18Z ∧
    min12J horizon18Z = 2 := by
  have hh : 1 < horizon18Z := by unfold horizon18Z; linarith only [floor18_z_two]
  have he := (floor18_unique floor18_z_pos).mpr rfl
  have hc : exp horizon18Z = 1+2*horizon18Z := by
    unfold horizon18Z
    rw [he]
    ring
  refine ⟨hh,hc,?_⟩
  rw [min12J,hc,div_eq_iff (zero_lt_one.trans hh).ne']
  ring

theorem horizon18_unique (hz : 0 < z) :
    exp z = 1+2*z ↔ z = horizon18Z := by
  have hs := floor18_unique (show 0 < 2*z by positivity)
  rw [mul_div_cancel_left₀ _ (by norm_num : (2:ℝ) ≠ 0)] at hs
  rw [hs,horizon18Z,eq_div_iff (by norm_num : (2:ℝ) ≠ 0),mul_comm z]

theorem horizon18_compare (hf : Tendsto f F (𝓝 z)) {w : ℝ} (hg : Tendsto g F (𝓝 w))
    (hl : z < w) : ∀ᶠ i in F, f i < g i := by
  obtain ⟨u,hu,hv⟩ := exists_between hl
  filter_upwards [hf.eventually (gt_mem_nhds hu),hg.eventually (lt_mem_nhds hv)]
    with i hi hj using lt_trans hi hj

end Selection
