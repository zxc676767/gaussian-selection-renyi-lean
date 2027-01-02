import Run18PhaseSlopeResult
import Run18PhaseRankTail

/-! The left phase at low entropy approaches one half by an explicit logarithmic derivative estimate, without any tameness assumption. -/
noncomputable section
open Real Set Filter
open scoped Topology
namespace Selection

variable {n k l m : ℕ} {α h u d : ℝ}

variable {x y a b c v e K L M β H : ℝ}
variable {F G : ℝ → ℝ} {w : ℝ}
variable {upper : Bool}
open MeasureTheory

theorem phaselimit18_diverge (ha : 1 < α) (hk : 0 < k) (hl : 0 < l) (hm : 0 < m)
    (lo : log k < h) (hi : h < log ((k:ℝ)+l+m)) (hh : h ≤ log ↑(k+l : ℕ))
    (he : EqOn G (phasechart18F k l m α h) (Ioo 0 1)) :
    Tendsto (fun u => deriv G u / G u) (𝓝[>] 0) atTop := by
  have ht : Tendsto (fun u : ℝ => (1/3) * u⁻¹) (𝓝[>] 0) atTop :=
    tendsto_inv_nhdsGT_zero.const_mul_atTop (by norm_num)
  apply tendsto_atTop_mono' _ _ ht
  filter_upwards [self_mem_nhdsWithin,
    mem_nhdsWithin_of_mem_nhds (Iio_mem_nhds (phaselow18_pos ha (k+l+m)))] with u hu hs
  have hd := (phaseslope18_result ha hk hl hm lo hi hh he (u:=u) ⟨hu,hs⟩).2
  simpa only [div_eq_mul_inv,mul_inv_rev,one_mul,mul_comm (u⁻¹)] using hd

theorem phaselimit18_theta (ha : 1 < α) (hk : 0 < k) (hl : 0 < l) (hm : 0 < m)
    (lo : log k < h) (hi : h < log ((k:ℝ)+l+m)) (hh : h ≤ log ↑(k+l : ℕ))
    (he : EqOn G (phasechart18F k l m α h) (Ioo 0 1)) :
    Tendsto (phasearc18Start G) (𝓝[>] 0) (𝓝 (1/2)) := by
  have hd := phaselimit18_diverge ha hk hl hm lo hi hh he
  have ht : Tendsto Real.arctan atTop (𝓝 (π/2)) :=
    Real.tendsto_arctan_atTop.mono_right nhdsWithin_le_nhds
  have hu := (ht.comp hd).div_const π
  rw [show π / 2 / π = 1/2 by field_simp [Real.pi_ne_zero]; ring] at hu
  apply hu.congr'
  filter_upwards [self_mem_nhdsWithin,
    mem_nhdsWithin_of_mem_nhds (Iio_mem_nhds (phaselow18_pos ha (k+l+m)))] with u hx hs
  rw [phasearc18Start,if_neg (phaseslope18_result ha hk hl hm lo hi hh he (u:=u) ⟨hx,hs⟩).1.ne']
  rfl

end Selection
