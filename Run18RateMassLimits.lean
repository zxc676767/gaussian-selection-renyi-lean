import Run18RateMassPower
import Run18CenterLawDenominator

/-! Limits of the lower and upper error terms in the mass sandwich. -/
noncomputable section
open Real Set Filter
open scoped Topology
namespace Selection

variable {ι : Type*} {F : Filter ι} {b : ι → ℝ} {u h x t y m s : ℝ}

variable {n : ℕ} {p : Fin (n+1) → ℝ} {j : Fin (n+1)}

variable {r g f : ι → ℝ} {N : ι → ℕ}

variable {a ε : ℝ} {l : ℕ}

theorem ratemass18_lower (hb : Tendsto b F (𝓝[>] 0)) (n : ℕ) :
    Tendsto (fun i => (-(n:ℝ)*b i*centerlaw18R (b i)^b i) / ratescale18R (b i))
      F (𝓝 0) := by
  have h := ((ratescale18_div hb).const_mul (-(n:ℝ))).mul (centerlaw18_pow_limit hb)
  rw [mul_zero,zero_mul] at h
  apply h.congr'
  filter_upwards with i
  ring

theorem ratemass18_upper (hb : Tendsto b F (𝓝[>] 0)) (hp : 0 < m)
    (hg : Tendsto g F (𝓝 m)) :
    Tendsto (fun i => g i * (b i + ((g i)^b i - 1)*centerlaw18R (b i)^b i) /
      ratescale18R (b i)) F (𝓝 0) := by
  have h := hg.mul ((ratescale18_div hb).add
    ((ratemass18_power hb hp hg).2.mul (centerlaw18_pow_limit hb)))
  rw [zero_mul,add_zero,mul_zero] at h
  apply h.congr'
  filter_upwards with i
  ring

end Selection
