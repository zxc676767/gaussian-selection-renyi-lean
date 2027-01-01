import Run18RareUniform
import Run18RaceKernel

noncomputable section
open Real Set Filter
open scoped Topology
namespace Selection

theorem race18_compact {ι : Type*} {l : Filter ι} {u z : ι → ℝ} {Z : ℝ}
    (hu : ∀ᶠ i in l, u i ∈ Icc (0:ℝ) 4)
    (step : ∀ f : Filter ι, f ≤ l → f.NeBot → ∀ x ∈ Icc (0:ℝ) 4,
      Tendsto u f (𝓝 x) → Tendsto z f (𝓝 Z)) : Tendsto z l (𝓝 Z) := by
  apply (Filter.tendsto_iff_ultrafilter _ _ _).mpr
  intro f hf
  have hh : Icc (0:ℝ) 4 ∈ Ultrafilter.map u f := hf hu
  obtain ⟨x,hx,ht⟩ := (isCompact_iff_ultrafilter_le_nhds'.mp isCompact_Icc) _ hh
  exact step f hf inferInstance x hx ht

theorem race18_inside {n : ℕ} [NeZero n] {p : Fin n → ℝ} {b h : ℝ}
    (s : Rare18Level b h) (hp : Orbit11Opt false (1+b) h p)
    (hw : 2*b*log (dagger18Size b) < 4) :
    floor18S p b ∈ Icc (0:ℝ) 4 ∧ floor18S p b ≤ floor18U n b := by
  obtain ⟨hr,hl⟩ := rare18_support s hp
  have hb := s.order.1
  have hx := (floor18_mesh hr hb).2
  have ht : 0 < ((positiveSupport p).card:ℝ) := Nat.cast_pos.mpr (support_pos hp.1)
  refine ⟨⟨(race18_k (by omega : 0 < (positiveSupport p).card-1) hb).1,?_⟩,
    hx.trans (mul_le_mul_of_nonneg_left (log_le_log ht (Nat.cast_le.mpr hl)) (by positivity))⟩
  by_cases hh : smallEnd p
  · have hk := smallEnd_support (show 1 < 1+b by linarith only [hb]) hp.1 hp.2.1 hh
    have hh' : (positiveSupport p).card ≤ 2 := by
      rw [hk]
      exact Nat.ceil_le.mpr (by
        push_cast
        exact ((lt_log_iff_exp_lt (by norm_num)).mp s.level.2).le)
    have hk' : (positiveSupport p).card-1 = 1 := by omega
    norm_num [floor18S,floor18U,hk']
  have he : (positiveSupport p).card ≤ dagger18Size b :=
    (dagger18_max hb).2 (Or.inr ⟨n,inferInstance,p,h,hp,hh,rfl⟩)
  exact hx.trans ((mul_le_mul_of_nonneg_left (log_le_log ht (Nat.cast_le.mpr he))
    (by positivity : 0 ≤ 2*b)).trans hw.le)

end Selection
