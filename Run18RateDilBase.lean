import Run18RateWidthResult
import Run18TailUniformResult

/-! The linear correction is the infinitesimal change of the leading profile under a single dilation of every positive coordinate. The identity extends to a zero coordinate. -/
noncomputable section
open Real Set Filter
open scoped Topology
namespace Selection

variable {ι : Type*} {F : Filter ι} {b : ι → ℝ} {u h x t y m s : ℝ}

variable {n : ℕ} {p : Fin (n+1) → ℝ} {j : Fin (n+1)}

variable {r g f : ι → ℝ} {N : ι → ℕ}

variable {a ε : ℝ} {l : ℕ}

def ratedil18K := ratequant18A / (2*tailtay18C)

def ratedil18D (u : ℝ) := 1 + ratedil18K * ratescale18R u

def ratedil18M (u h : ℝ) := centerlaw18M u h / ratedil18D u

theorem ratedil18_positive : 0 < ratedil18K :=
  div_pos ratequant18_pos (mul_pos (by norm_num) tailunif18_pos)

theorem ratedil18_constant :
    ratedil18K = exp horizon18Z / (2*(2*horizon18Z-1)^3) := by
  rw [ratedil18K,ratequant18A,tailtay18C,div_div]
  congr 1
  ring

theorem ratedil18_identity (hd : 0 < x) (y : ℝ) :
    x * shiftpair18F (y/x) = shiftpair18F y +
      2*log x * ratecost18P y + (log x)^2 * y := by
  by_cases hy : y = 0
  · simp [hy,shiftpair18_zero,ratecost18_zero]
  rw [shiftpair18F,shiftpair18F,ratecost18P,Real.log_div hy hd.ne']
  field_simp
  ring

end Selection
