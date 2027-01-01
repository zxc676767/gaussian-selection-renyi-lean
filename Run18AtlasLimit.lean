import Run18AtlasBase
import Run18RareResult

/-! The exact cutoff shares the sharp exponential rate of the larger
bound that also includes exceptional shapes of minimal support. -/
noncomputable section
open Real Set Filter
open scoped Topology
namespace Selection


theorem atlas18_exception :
    ∀ᶠ b in 𝓝[>] (0:ℝ), ∀ p : Fin (rare18N b) → ℝ,
      Orbit11Opt false (1+b) (rare18H b) p →
      (positiveSupport p).card ∈ atlas18Set b := by
  have hz := floor18_z_pos.trans dagger18_point.bounds.1
  filter_upwards [self_mem_nhdsWithin,rare18_ready,rare18_uniform_lower hz]
    with b hb h hu
  intro p hp
  have hb' : 0 < b := hb
  have ha : 1 < 1+b := by linarith only [hb']
  refine Or.inr ⟨rare18N b,rare18H b,(list12_win_iff ha).mpr ⟨p,hp,rfl⟩,?_⟩
  have hm := (rare18_support h.1 hp).1
  have hh : ⌈exp (rare18H b)⌉₊ ≤ 2 := by
    exact Nat.ceil_le.mpr (by
      push_cast
      exact ((lt_log_iff_exp_lt (by norm_num)).mp h.1.level.2).le)
  by_contra! hc
  have hi : (positiveSupport p).card-1 = 1 := by omega
  have he := hu p hp
  simp [floor18S,floor18U,hi] at he

theorem atlas18_limit :
    Tendsto (fun b : ℝ => 2*b*log (atlas18Base b)) (𝓝[>] 0) (𝓝 dagger18Z) := by
  apply tendsto_order.mpr
  constructor
  · intro t ht
    filter_upwards [self_mem_nhdsWithin,rare18_attained,atlas18_exception,
      rare18_uniform ht (lt_add_one dagger18Z)] with b hb h he hu
    obtain ⟨p,hp⟩ := h
    have hb' : 0 < b := hb
    have hs := (atlas18_greatest hb').2 (he p hp)
    exact (hu p hp).2.1.trans_le (mul_le_mul_of_nonneg_left
      (log_le_log (Nat.cast_pos.mpr (support_pos hp.1)) (Nat.cast_le.mpr hs))
      (by positivity))
  intro w hw
  filter_upwards [self_mem_nhdsWithin,(tendsto_order.mp rare18_size_limit).2 _ hw]
    with b hb hu
  have hb' : 0 < b := hb
  obtain ⟨hl,hs,_⟩ := atlas18_bounds hb'
  exact lt_of_le_of_lt (mul_le_mul_of_nonneg_left
    (log_le_log (Nat.cast_pos.mpr hl) (Nat.cast_le.mpr hs))
    (show 0 ≤ 2*b by positivity)) hu

end Selection
