import Run18RareUniform

/-! Both assertions of Theorem 36. The conditional quantifier over
optimizers is complemented by existence at the prescribed inputs. -/
noncomputable section
open Real Filter Set
open scoped Topology
namespace Selection

theorem rare18_attained :
    ∀ᶠ b in 𝓝[>] (0:ℝ), ∃ p : Fin (rare18N b) → ℝ,
      Orbit11Opt false (1+b) (rare18H b) p := by
  filter_upwards [self_mem_nhdsWithin,rare18_ready] with b hb h
  have hb' : 0 < b := hb
  have hm := (rare18_mesh hb').1
  have hl : log 2 ≤ log (rare18N b) :=
    log_le_log (by norm_num) (by exact_mod_cast (show 2 ≤ rare18N b by omega))
  exact orbit12_achieved false (show 1 < 1+b by linarith only [hb'])
    ⟨h.1.level.1.le,h.1.level.2.le.trans hl⟩

theorem rare18_size_limit :
    Tendsto (fun b : ℝ => 2*b*log (dagger18Size b)) (𝓝[>] 0) (𝓝 dagger18Z) := by
  apply tendsto_order.mpr
  constructor
  · intro t ht
    filter_upwards [self_mem_nhdsWithin,rare18_attained,rare18_uniform ht
      (lt_add_one dagger18Z)] with b hb h hu
    obtain ⟨p,hp⟩ := h
    have hb' : 0 < b := hb
    obtain ⟨he,hl,_⟩ := hu p hp
    have hs : (positiveSupport p).card ≤ dagger18Size b :=
      (dagger18_max hb').2 (Or.inr ⟨rare18N b,inferInstance,p,rare18H b,hp,he,rfl⟩)
    exact hl.trans_le (mul_le_mul_of_nonneg_left
      (log_le_log (Nat.cast_pos.mpr (support_pos hp.1)) (Nat.cast_le.mpr hs))
      (by positivity))
  intro w hw
  exact (dagger18_window floor18_z_pos hw).mono fun _ h => h.2

theorem rare18_every {ι : Type*} {l : Filter ι} {b : ι → ℝ}
    (p : ∀ i, Fin (rare18N (b i)) → ℝ) (hb : Tendsto b l (𝓝[>] 0))
    (hp : ∀ᶠ i in l, Orbit11Opt false (1+b i) (rare18H (b i)) (p i)) :
    Tendsto (fun i => 2*b i*log (positiveSupport (p i)).card) l (𝓝 dagger18Z) := by
  apply tendsto_order.mpr
  constructor
  · intro t ht
    filter_upwards [hp,hb.eventually (rare18_uniform ht (lt_add_one dagger18Z))]
      with i hi hu using (hu (p i) hi).2.1
  intro w hw
  filter_upwards [hp,hb.eventually
    (rare18_uniform (floor18_z_pos.trans dagger18_point.bounds.1) hw)]
    with i hi hu using (hu (p i) hi).2.2

end Selection
