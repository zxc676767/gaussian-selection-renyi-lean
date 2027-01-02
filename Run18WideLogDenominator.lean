import Run18RateFixCenter
import Run18CenterLawEntropy

/-! The logarithm of the entropy normalization is constant to little-oh precision on the displacement scale. -/
noncomputable section
open Real Set Filter
open scoped Topology
namespace Selection

variable {ι : Type*} {F : Filter ι} {b : ι → ℝ} {u h x t y m s : ℝ}

variable {n : ℕ} {p : Fin (n+1) → ℝ} {j : Fin (n+1)}

variable {r g f : ι → ℝ} {N : ι → ℕ}

variable {a ε : ℝ} {l : ℕ}

theorem widelog18_denominator (hb : Tendsto b F (𝓝[>] 0)) :
    RateFix18 F b (fun i => log (centerlaw18D (b i))) (log centerlaw18L) := by
  have he := (ratefix18_center hb).comp
    (show DifferentiableAt ℝ (fun z : ℝ => exp (-z)) horizon18Z from
      differentiableAt_id.neg.exp)
  have hx := ((RateFix18.const F b 1).add (ratefix18_small hb)).sub he
  have hd : RateFix18 F b (fun i => centerlaw18D (b i)) centerlaw18L := by
    rw [add_zero] at hx
    apply hx.congr
    filter_upwards with i
    rw [centerlaw18D,centerlaw18_power]
  exact hd.comp (Real.differentiableAt_log centerlaw18_pos.ne')

theorem widelog18_mass (hp : 0 < m) (hm : Tendsto g F (𝓝 m))
    (ha : Tendsto (fun i => (g i-m)/(r i*m)) F (𝓝 a)) :
    Tendsto (fun i => (log (g i)-log m)/r i) F (𝓝 a) := by
  have he : Tendsto (fun i => (g i-m)/r i) F (𝓝 (a*m)) := by
    apply (ha.mul_const m).congr'
    filter_upwards with i
    rw [← div_div,div_mul_cancel₀ _ hp.ne']
  have ht := ratescale18_comp (Real.hasDerivAt_log hp.ne') hm he
  simpa only [mul_assoc,mul_inv_cancel₀ hp.ne',mul_one] using ht

end Selection
