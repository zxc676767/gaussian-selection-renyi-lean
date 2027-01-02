import Run18ThinPriceResult

/-! The same comparison controls both the price test and the polynomially rescaled error. -/
noncomputable section
open Real Set Filter
open scoped Topology
namespace Selection

variable {ι : Type*} {F : Filter ι} {b : ι → ℝ} {u h x t y m s : ℝ}

variable {n : ℕ} {p : Fin (n+1) → ℝ} {j : Fin (n+1)}

variable {r g f : ι → ℝ} {N : ι → ℕ}

variable {a ε : ℝ} {l : ℕ}

variable {d k z : ℝ} {q : ℕ}

theorem thinoverlap18_trigger (hk : 1 ≤ k) (hd : 0 < d) (hs : 0 < s)
    (hx : 0 ≤ x) (hε : ε ≤ 1/2)
    (hh : k^q*d*x < ε*(2*s*exp (-k)/d)) :
    s*exp (-k)/d + d*x < 2*s*exp (-k)/d := by
  have hl : d*x ≤ k^q*d*x := mul_le_mul_of_nonneg_right
    (le_mul_of_one_le_left hd.le (one_le_pow₀ hk)) hx
  have hu := mul_le_mul_of_nonneg_right hε (by positivity : 0 ≤ 2*s*exp (-k)/d)
  have hq : 2*s*exp (-k)/d = 2*(s*exp (-k)/d) := by ring
  linarith only [hl,hh,hu,hq]

theorem thinoverlap18_rescale (hd : 0 < d) (hk : 0 ≤ k)
    (hy : 0 ≤ y) (hc : y ≤ d^2*(2*x)) (hε : t ≤ ε/(4*s)) (hs : 0 < s)
    (hh : k^q*d*x < t*(2*s*exp (-k)/d)) :
    |k^q*y/exp (-k)| < ε := by
  rw [abs_of_nonneg (by positivity : 0 ≤ k^q*y/exp (-k)),div_lt_iff₀ (exp_pos _)]
  calc
    _ ≤ k^q*(d^2*(2*x)) := mul_le_mul_of_nonneg_left hc (by positivity)
    _ = (2*d)*(k^q*d*x) := by ring
    _ < (2*d)*(t*(2*s*exp (-k)/d)) := mul_lt_mul_of_pos_left hh (by positivity)
    _ ≤ (2*d)*(ε/(4*s)*(2*s*exp (-k)/d)) := by gcongr
    _ = _ := by field_simp; ring

end Selection
