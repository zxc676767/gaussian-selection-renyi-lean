import Run18TinyMinBound
import Run18TailCorrectPrice

/-! Exact conversion of a bounded centered width into an upper bound on the leading scale. -/
noncomputable section
open Real Set Filter
open scoped Topology
namespace Selection

variable {ι : Type*} {F : Filter ι} {b : ι → ℝ} {u h x t y m s : ℝ}

variable {n : ℕ} {p : Fin (n+1) → ℝ} {j : Fin (n+1)}

variable {r g f : ι → ℝ} {N : ι → ℕ}

variable {a ε : ℝ} {l : ℕ}

def wideupper18U (u h s : ℝ) :=
  centererr18R u / √(centerlaw18K u) * (tailcharge18B u h/(1+u)) +
    s/(centerlaw18K u)^2

theorem wideupper18_bound (hk : 0 < centerlaw18K u) (hh : tailwidth18Z p u h ≤ s) :
    gaussianWidth p / centerlaw18R u / √(centerlaw18K u) ≤ wideupper18U u h s := by
  have hv := (le_div_iff₀' (by positivity : 0 < (√(centerlaw18K u))^3)).mpr hh
  have he : (centerlaw18K u)^2 = (√(centerlaw18K u))^3 * √(centerlaw18K u) := by
    rw [←pow_succ,show 3+1=2*2 by decide,pow_mul,sq_sqrt hk.le]
  rw [wideupper18U,he,←div_div,div_mul_eq_mul_div,←add_div]
  apply div_le_div_of_nonneg_right _ (sqrt_nonneg _)
  linarith only [hv]

end Selection
