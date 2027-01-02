import Run18StarPowerMills

/-! The dimension factor enters only through the square of the number of followers after absorbing three powers of the tail probability. -/
noncomputable section
open Real Set Filter
open scoped Topology
namespace Selection

variable {ι : Type*} {F : Filter ι} {b : ι → ℝ} {u h x t y m s : ℝ}

variable {n : ℕ} {p : Fin (n+1) → ℝ} {j : Fin (n+1)}

variable {r g f : ι → ℝ} {N : ι → ℕ}

variable {a ε : ℝ} {l : ℕ}

variable {d k z : ℝ} {q : ℕ}

theorem thinscale18_scale (hk : 0 ≤ k) (hd : 0 < d) (hs : 0 < s)
    (hb : d ≤ exp (a*k)) (hx : x = 2*s*exp (-k)/d)
    (hl : z^2 ≤ 3*k) (q : ℕ) :
    (k^q*d)^3 * (6*z*x)^4 ≤
      23328*s*(k^(q*3+2)*exp (-(1-2*a)*k))*x^3 := by
  have hx' : 0 < x := by rw [hx]; positivity
  have he : d*x = 2*s*exp (-k) := by rw [hx,mul_div_cancel₀ _ hd.ne']
  have hg : z^4 ≤ (3*k)^2 := by
    rw [show z^4 = (z^2)^2 by ring]
    exact pow_le_pow_left₀ (sq_nonneg _) hl _
  calc
    _ = 1296*k^(q*3)*d^2*z^4*(d*x)*x^3 := by rw [pow_mul]; ring
    _ ≤ 1296*k^(q*3)*exp (a*k)^2*(3*k)^2*(2*s*exp (-k))*x^3 := by
      rw [he]
      gcongr
    _ = _ := by
      rw [pow_add,show exp (-(1-2*a)*k) = exp (a*k)^2 * exp (-k) by
        rw [sq,←exp_add,←exp_add]; congr 1; ring]
      ring

end Selection
