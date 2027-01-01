import Run18RaceFit
import Run18RareRate

noncomputable section
open Real Set Filter
open scoped Topology
namespace Selection

variable {ι : Type*} {l : Filter ι} {b h y u z : ι → ℝ} {D U : ℝ}

theorem race18_num (hy : Tendsto y l (𝓝 D)) (hu : Tendsto u l (𝓝 U)) :
    Tendsto (fun i => race18W (y i) (u i)) l (𝓝 (race18W D U)) := by
  have he := (race18_continuous.tendsto (D,U)).comp (hy.prod_mk_nhds hu)
  exact he

theorem race18_low (hc : Tendsto b l (𝓝 0)) (hy : Tendsto y l (𝓝 D))
    (hu : Tendsto u l (𝓝 U)) (hp : 0 < D) (hq : 0 ≤ U) :
    Tendsto (fun i => (race18W (y i) (u i) - 8*√(b i))/(floor18A (y i+u i)+b i)) l
      (𝓝 (race18G D U)) := by
  have ha := floor18_a_pos (add_pos_of_pos_of_nonneg hp hq)
  have hm := (floor18_a_limit (hy.add hu)).add hc
  rw [add_zero] at hm
  have hl := ((race18_num hy hu).sub (floor18_small hc 8)).div hm ha.ne'
  rw [sub_zero] at hl
  exact hl

theorem race18_high (hc : Tendsto b l (𝓝 0)) (hy : Tendsto y l (𝓝 D))
    (hu : Tendsto u l (𝓝 U)) (hp : 0 < D) (hq : 0 ≤ U) :
    Tendsto (fun i => (race18W (y i) (u i) + 2*b i/√(y i))/floor18A (y i+u i)) l
      (𝓝 (race18G D U)) := by
  have ha := floor18_a_pos (add_pos_of_pos_of_nonneg hp hq)
  have ha' := (hc.const_mul 2).div hy.sqrt (sqrt_pos.mpr hp).ne'
  rw [mul_zero,zero_div] at ha'
  have ht := ((race18_num hy hu).add ha').div (floor18_a_limit (hy.add hu)) ha.ne'
  rw [add_zero] at ht
  exact ht

theorem race18_limit (hb : Tendsto b l (𝓝[>] 0))
    (hd : Tendsto (fun i => rare18T (b i) (h i)) l (𝓝 D))
    (hu : Tendsto u l (𝓝 U)) (hp : 0 < D) (hq : 0 ≤ U)
    (hf : ∀ᶠ i in l, Race18Fit (b i) (h i) (u i) (z i) (y i)) :
    Tendsto z l (𝓝 (race18G D U)) := by
  have hc := rare18_zero.comp hb
  change Tendsto b l (𝓝 0) at hc
  have hh := hd.add (rare18_error_limit.comp hb)
  rw [add_zero] at hh
  have hy : Tendsto y l (𝓝 D) := tendsto_of_tendsto_of_tendsto_of_le_of_le' hd hh
    (hf.mono (fun _ h => h.low)) (hf.mono (fun _ h => h.high))
  have ha := floor18_a_pos (add_pos_of_pos_of_nonneg hp hq)
  have hx := floor18_a_limit (hy.add hu)
  have hm := hx.add hc
  rw [add_zero] at hm
  refine tendsto_of_tendsto_of_tendsto_of_le_of_le' (race18_low hc hy hu hp hq)
    (race18_high hc hy hu hp hq) ?_ ?_
  · filter_upwards [hf,(tendsto_order.mp hm).1 _ ha] with i hi h0
    exact (div_le_iff₀ h0).mpr hi.lower
  filter_upwards [hf,(tendsto_order.mp hx).1 _ ha] with i hi h0
  exact (le_div_iff₀ h0).mpr hi.upper

end Selection
