import Run18RareDecay
import Run18DaggerSize
import Orbit12Profile

/-! The estimates hold simultaneously for every optimizer. In particular
no continuity, sorting or choice of a branch is needed. -/
noncomputable section
open Real Filter Set
open scoped Topology
namespace Selection

theorem rare18_uniform_lower {t : ℝ} (ht : t < dagger18Z) :
    ∀ᶠ b in 𝓝[>] (0:ℝ), ∀ p : Fin (rare18N b) → ℝ,
      Orbit11Opt false (1+b) (rare18H b) p → t < floor18S p b := by
  have hz := floor18_z_pos.trans dagger18_point.bounds.1
  obtain ⟨x,hx,hx'⟩ := exists_between (max_lt_iff.mpr ⟨ht,hz⟩)
  have hp := (le_max_right _ _).trans_lt hx
  filter_upwards [rare18_beyond (show √x < rare18S from sqrt_lt_sqrt hp.le hx')]
    with b hb
  intro p he
  apply lt_of_lt_of_le ((le_max_left _ _).trans_lt hx)
  by_contra! hu
  exact (hb p he).not_le (sqrt_le_sqrt hu.le)

theorem rare18_uniform {t w : ℝ} (ht : t < dagger18Z) (hw : dagger18Z < w) :
    ∀ᶠ b in 𝓝[>] (0:ℝ), ∀ p : Fin (rare18N b) → ℝ,
      Orbit11Opt false (1+b) (rare18H b) p →
        ¬smallEnd p ∧ floor18U (positiveSupport p).card b ∈ Ioo t w := by
  have hz := floor18_z_pos.trans dagger18_point.bounds.1
  have he := (floor18_mesh_limit rare18_zero).const_add dagger18Z
  rw [add_zero] at he
  filter_upwards [self_mem_nhdsWithin,rare18_ready,rare18_uniform_lower ht,
    rare18_uniform_lower hz,(tendsto_order.mp he).2 _ hw] with b hb h hl hv hr
  intro p hp
  have hb' : 0 < b := hb
  have hm := (rare18_support h.1 hp).1
  have hx := floor18_mesh hm hb'
  have hs := hv p hp
  have hc : ¬smallEnd p := by
    intro hh
    have hk := smallEnd_support (show 1 < 1+b by linarith only [hb']) hp.1 hp.2.1 hh
    have hh' : (positiveSupport p).card ≤ 2 := by
      rw [hk]
      exact Nat.ceil_le.mpr (by
        push_cast
        exact ((lt_log_iff_exp_lt (by norm_num)).mp h.1.level.2).le)
    have hk' : (positiveSupport p).card-1 = 1 := by omega
    simp [floor18S,floor18U,hk'] at hs
  refine ⟨hc,(hl p hp).trans_le hx.2,?_⟩
  have hu := (rare18_estimate h.1 h.2.1 h.2.2 hp).2.1
  exact (sub_le_iff_le_add.mp (hx.1.trans hu)).trans_lt hr

end Selection
