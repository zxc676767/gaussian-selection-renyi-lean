import Run18RateFixBase

/-! Smooth operations preserve an error smaller than the logarithmic scale. Only the limit in each denominator needs to be nonzero. -/
noncomputable section
open Real Set Filter
open scoped Topology
namespace Selection

variable {ι : Type*} {F : Filter ι} {b : ι → ℝ} {u h x t y m s : ℝ}

variable {n : ℕ} {p : Fin (n+1) → ℝ} {j : Fin (n+1)}

variable {r g f : ι → ℝ} {N : ι → ℕ}

variable {a ε : ℝ} {l : ℕ}

theorem RateFix18.inv (hf : RateFix18 F b f x) (hx : x ≠ 0) :
    RateFix18 F b (fun i => (f i)⁻¹) x⁻¹ :=
  hf.comp (differentiableAt_inv hx)

theorem RateFix18.div (hf : RateFix18 F b f x) (hg : RateFix18 F b g y) (hy : y ≠ 0) :
    RateFix18 F b (fun i => f i / g i) (x/y) := by
  simpa only [div_eq_mul_inv] using hf.mul (hg.inv hy)

theorem RateFix18.pow (hf : RateFix18 F b f x) (n : ℕ) :
    RateFix18 F b (fun i => (f i)^n) (x^n) :=
  hf.comp ((differentiableAt_id' (𝕜:=ℝ) (x:=x)).pow n)

theorem RateFix18.exp (hf : RateFix18 F b f x) :
    RateFix18 F b (fun i => Real.exp (f i)) (Real.exp x) :=
  hf.comp Real.differentiableAt_exp

theorem RateFix18.sqrt (hf : RateFix18 F b f x) (hx : 0 < x) :
    RateFix18 F b (fun i => √(f i)) (√x) :=
  hf.comp (Real.hasDerivAt_sqrt hx.ne').differentiableAt

end Selection
