import Run18RaceSandwich
import Run18RaceLevel
import Run18RaceWitness

noncomputable section
open Real Set Filter
open scoped Topology
namespace Selection

variable {ι : Type*} {l : Filter ι} {b h u z w : ι → ℝ} {D U Z : ℝ}

theorem race18_data (hb : Tendsto b l (𝓝[>] 0))
    (hd : Tendsto (fun i => rare18T (b i) (h i)) l (𝓝 D))
    (hu : Tendsto u l (𝓝 U)) (hp : 0 < D) (hq : 0 ≤ U)
    (hf : ∀ᶠ i in l, Race18Data (b i) (h i) (u i) (z i)) :
    Tendsto z l (𝓝 (race18G D U)) := by
  let y i := Classical.epsilon (Race18Fit (b i) (h i) (u i) (z i))
  exact race18_limit (y := y) hb hd hu hp hq
    (hf.mono fun _ hi => Classical.epsilon_spec hi)

theorem race18_convert {b h : ℝ} (s : Rare18Level b h) (w : ℝ) :
    race18Z b h w * (rare18Q b h/(b*h)) = w/(h*√b) := by
  have hb := s.order.1
  have hh := s.level.1
  have hs := sqrt_pos.mpr hb
  have hq := (rare18_charge hb hh).1
  rw [race18Z,← mul_div_assoc,div_mul_cancel₀ _ hq.ne']
  field_simp
  linarith only [congrArg (fun y => w*h*y) (sq_sqrt hb.le)]

theorem race18_normalize (hb : Tendsto b l (𝓝[>] 0))
    (hs : ∀ᶠ i in l, Rare18Level (b i) (h i))
    (hz : Tendsto (fun i => race18Z (b i) (h i) (w i)) l (𝓝 Z)) :
    Tendsto (fun i => w i/(h i*√(b i))) l (𝓝 Z) := by
  have he := hz.mul (race18_charge hb hs)
  rw [mul_one] at he
  exact he.congr' (hs.mono fun _ hi => race18_convert hi _)

end Selection
