import Run18DaggerMaximum
import Run18DaggerScore
import Run18DaggerResidual
import Run18FloorStar

/-! Upper half of Theorem 36 with an explicit logarithmic remainder. -/
noncomputable section
open Real Filter
open scoped Topology
namespace Selection

theorem dagger18_size {b : ℝ} (hb : 0 < b) :
    2*b*log (dagger18Size b) ≤
      max 0 (dagger18Z + b*log (2*π*dagger18Z/b)) ∧
    2*b*log (dagger18Size b) ≤ dagger18Z + 6*√dagger18Z*√b := by
  have hz := floor18_z_pos.trans dagger18_point.bounds.1
  rcases (dagger18_max hb).1 with h|⟨n,hn,p,h,hp,he,hr⟩
  · rw [h,Nat.cast_one,log_one,mul_zero]
    exact ⟨le_max_left _ _,by positivity⟩
  letI : NeZero n := hn
  obtain ⟨S,hs,hu,hc⟩ := dagger18_score (show 1 < 1+b by linarith only [hb]) hp he
  rw [show 1+b-1 = b by ring] at hu
  rw [←hr]
  have ht : 0 < ((positiveSupport p).card:ℝ) := Nat.cast_pos.mpr (support_pos hp.1)
  exact ⟨(dagger18_residual hb hs ht hu hc).trans (le_max_right _ _),
    dagger18_rough hb hs ht hu hc⟩

theorem dagger18_window {t w : ℝ} (ht : t < floor18Z) (hw : dagger18Z < w) :
    ∀ᶠ b in 𝓝[>] (0:ℝ), 2*b*log (dagger18Size b) ∈ Set.Ioo t w := by
  have hb : Tendsto (fun b : ℝ => b) (𝓝[>] 0) (𝓝 0) :=
    tendsto_id.mono_left nhdsWithin_le_nhds
  have he := (floor18_small hb (6*√dagger18Z)).const_add dagger18Z
  rw [add_zero] at he
  filter_upwards [self_mem_nhdsWithin,(tendsto_order.mp floor18_star).1 _ ht,
    (tendsto_order.mp he).2 _ hw] with b hb' hl hr
  have hpos : 0 < b := hb'
  exact ⟨hl.trans_le (mul_le_mul_of_nonneg_left (dagger18_entropy hpos) (by positivity)),
    (dagger18_size hpos).2.trans_lt hr⟩

end Selection
