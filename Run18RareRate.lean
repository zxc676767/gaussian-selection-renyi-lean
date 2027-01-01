import Run18RareLevel

noncomputable section
open Real Filter Set
open scoped Topology
namespace Selection

theorem rare18_zero : Tendsto (fun b : ℝ => b) (𝓝[>] 0) (𝓝 0) :=
  tendsto_id.mono_left nhdsWithin_le_nhds

theorem rare18_error_limit : Tendsto rare18Error (𝓝[>] 0) (𝓝 0) := by
  have h := (Real.continuous_mul_log.tendsto (0:ℝ)).comp rare18_zero
  unfold rare18Error
  simpa only [Function.comp_def,zero_mul,mul_zero,sub_zero] using
    (((rare18_zero.const_mul 2).mul_const (log 4)).sub (h.const_mul 2))

theorem rare18_u_limit : Tendsto rare18U (𝓝[>] 0) (𝓝 dagger18Z) := by
  have hl := (floor18_mesh_limit rare18_zero).const_sub dagger18Z
  rw [sub_zero] at hl
  apply tendsto_of_tendsto_of_tendsto_of_le_of_le' hl (tendsto_const_nhds (x := dagger18Z))
  · filter_upwards [self_mem_nhdsWithin] with b hb using (rare18_mesh hb).2.2.1
  filter_upwards [self_mem_nhdsWithin] with b hb using (rare18_mesh hb).2.2.2

theorem rare18_ready :
    ∀ᶠ b in 𝓝[>] (0:ℝ), Rare18Level b (rare18H b) ∧
      rare18T b (rare18H b) = rare18D ∧ rare18D+rare18Error b ≤ rare18U b := by
  obtain ⟨z,hz,hz'⟩ := exists_between rare18_d.2.2
  have hl := rare18_error_limit.const_add rare18D
  rw [add_zero] at hl
  have hh := rare18_zero.const_mul 2
  rw [mul_zero] at hh
  filter_upwards [self_mem_nhdsWithin,(tendsto_order.mp rare18_zero).2 _ zero_lt_one,
    (tendsto_order.mp hh).2 _ rare18_d.1,(tendsto_order.mp hl).2 _ hz,
    (tendsto_order.mp rare18_u_limit).1 _ hz'] with b hb hb' ht hu hv
  have hs := rare18_level hb hb'.le ht.le
  exact ⟨hs.1,hs.2,(hu.trans hv).le⟩

end Selection
