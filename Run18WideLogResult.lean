import Run18WideLogError
import Run18WideLogIdentity
import Run18WideLogDenominator

/-! Transfer of a relative first correction in normalized mass to the logarithm of the original entropy. -/
noncomputable section
open Real Set Filter
open scoped Topology
namespace Selection

variable {ι : Type*} {F : Filter ι} {b : ι → ℝ} {u h x t y m s : ℝ}

variable {n : ℕ} {p : Fin (n+1) → ℝ} {j : Fin (n+1)}

variable {r g f : ι → ℝ} {N : ι → ℕ}

variable {a ε : ℝ} {l : ℕ}

def widelog18Base (u m : ℝ) := log (m*centerlaw18L) - centerlaw18K u - log u

theorem widelog18_result (hp : 0 < m) (hb : Tendsto b F (𝓝[>] 0))
    (hm : Tendsto (fun i => centerlaw18M (b i) (f i)) F (𝓝 m))
    (ha : Tendsto (fun i => (centerlaw18M (b i) (f i)-m)/(ratescale18R (b i)*m))
      F (𝓝 a)) :
    Tendsto (fun i => (log (f i)-widelog18Base (b i) m) / ratescale18R (b i)) F (𝓝 a) := by
  have hf := centerlaw18_entropy hp hb hm
  have ht := ((widelog18_mass hp hm ha).add (widelog18_denominator hb).2).add
    (widelog18_small hb hf)
  rw [add_zero,add_zero] at ht
  apply ht.congr'
  filter_upwards [(tendsto_nhdsWithin_iff.mp hb).2,(tendsto_nhdsWithin_iff.mp hf).2,
    centerlaw18_d_pos hb] with i hu hh hd
  rw [widelog18Base,widelog18_identity hu hh hd hp,add_div,add_div]

end Selection
