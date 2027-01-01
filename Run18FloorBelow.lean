import Run18FloorWitness
import Run18FloorRate
import Orbit12Profile

/-! At every fixed positive scale below the stationary point we can
realize the competing row, with an ambient dimension chosen by rounding up. -/
noncomputable section
open Real Filter Set
open scoped Topology
namespace Selection

theorem floor18_below {t : ℝ} (ht : 0 < t) (hz : t < floor18Z) :
    ∀ᶠ b in 𝓝[>] (0:ℝ), t ≤ 2*b*floor18Star b := by
  have hb : Tendsto (fun b : ℝ => b) (𝓝[>] 0) (𝓝 0) :=
    tendsto_id.mono_left nhdsWithin_le_nhds
  have hm := floor18_mesh_limit hb
  have ha := floor18_a_pos ht
  have hu := floor18_coeff hb (tendsto_const_nhds (x := t))
  have hf := floor18_f_limit floor18_z_pos
    (show Tendsto (fun b => floor18Z-2*b*log 2) (𝓝[>] (0:ℝ)) (𝓝 floor18Z) by
      simpa only [sub_zero] using hm.const_sub floor18Z)
  have hl := (hf.const_mul (floor18A t)).add (floor18_small hb 10)
  rw [add_zero] at hl
  have hr := hu.mul_const (floor18F t)
  obtain ⟨u,hu₁,hu₂⟩ := exists_between (mul_lt_mul_of_pos_left
    (floor18_f_left ⟨ht,hz.le⟩ ⟨floor18_z_pos,le_rfl⟩ hz) ha)
  filter_upwards [self_mem_nhdsWithin,(tendsto_order.mp hm).2 _ ht,
    (tendsto_order.mp hu).1 _ ha,(tendsto_order.mp hl).2 _ hu₁,
    (tendsto_order.mp hr).1 _ hu₂] with b hb' hm' hu' hl' hr'
  have hp : 0 < b := hb'
  have hex := mul_pos (by norm_num : (0:ℝ) < 2) hp
  let n := ⌈exp (floor18Z / (2*b))⌉₊
  have hn : 0 < n := Nat.ceil_pos.mpr (exp_pos _)
  letI : NeZero n := ⟨hn.ne'⟩
  have he : floor18Z ≤ floor18U n b := by
    rw [floor18U,mul_comm (2*b),←div_le_iff₀ hex]
    exact (le_log_iff_exp_le (Nat.cast_pos.mpr hn)).mpr (Nat.le_ceil _)
  let h := t/(2*b)
  have hd : log 2 < h := (lt_div_iff₀ hex).mpr ((mul_comm _ _).trans_lt hm')
  have hhn : h ∈ Icc 0 (log n) :=
    ⟨(div_pos ht hex).le,(div_le_iff₀ hex).mpr ((hz.le.trans he).trans_eq (mul_comm _ _))⟩
  obtain ⟨p,ho⟩ := orbit12_achieved false (show 1 < 1+b by linarith only [hp]) hhn
  have hs : Floor18Case b h p := ⟨hp,hd,ho⟩
  have hh : floor18T b h = t := mul_div_cancel₀ _ hex.ne'
  have hw : ¬smallEnd p := floor18_witness hs (hh.trans_lt hz) he (hm'.trans hz)
    (by rw [hh];exact hu') (by rw [hh];exact hl'.trans hr')
  exact hh.symm.trans_le (mul_le_mul_of_nonneg_left
    (floor18_le_star hp ⟨n,inferInstance,p,ho,hw⟩) hex.le)

end Selection
