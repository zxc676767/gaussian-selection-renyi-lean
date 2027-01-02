import Run18ThinScaleMills
import Run18ThinScaleScale
import Run18ThinScaleLimit

/-! For each actual multiplicity choose a threshold whose single tail is prescribed and whose total overlap is negligible at every polynomial order. -/
noncomputable section
open Real Set Filter
open scoped Topology
namespace Selection

variable {ι : Type*} {F : Filter ι} {b : ι → ℝ} {u h x t y m s : ℝ}

variable {n : ℕ} {p : Fin (n+1) → ℝ} {j : Fin (n+1)}

variable {r g f : ι → ℝ} {N : ι → ℕ}

variable {a ε : ℝ} {l : ℕ}

variable {d k z : ℝ} {q : ℕ}

theorem thinscale18_result (ha : a < 1/2) (hs : 1 ≤ s) (q : ℕ) (he : 0 < ε) :
    ∀ᶠ k : ℝ in atTop, ∀ d : ℝ, 1 ≤ d → d ≤ exp (a*k) →
      ∃ z : ℝ, 1 ≤ z ∧ gaussianPhi (-z) = 2*s*exp (-k)/d ∧
        k^q*d*exp (-((√2*z)^2)/3) < ε*(2*s*exp (-k)/d) := by
  filter_upwards [thinscale18_small ha s q he] with k hk
  intro d hd hb
  have hd' := zero_lt_one.trans_le hd
  have hs' := zero_lt_one.trans_le hs
  have hk' := zero_le_one.trans hk.1
  let x := 2*s*exp (-k)/d
  have hx : 0 < x := by unfold x; positivity
  have hu : x ≤ gaussianPhi (-1) :=
    (div_le_self (by positivity : 0 ≤ 2*s*exp (-k)) hd).trans hk.2.1
  obtain ⟨z,hz,hg,hl⟩ := star18_quantile hx hu
  refine ⟨z,hz,hg,?_⟩
  have ht := thinscale18_scale hk' hd' hs' hb (show x = _ from rfl)
    (hl.trans (thinscale18_log hk' hd hs ha hb)) q
  have hf : (k^q*d*exp (-((√2*z)^2)/3))^3 < (ε*x)^3 := by
    rw [mul_pow,mul_pow ε]
    exact ((mul_le_mul_of_nonneg_left (thinscale18_cube hz hg)
      (by positivity : 0 ≤ (k^q*d)^3)).trans ht).trans_lt
      (mul_lt_mul_of_pos_right hk.2.2 (pow_pos hx 3))
  exact lt_of_not_ge fun h => not_le_of_gt hf (pow_le_pow_left₀ (mul_pos he hx).le h 3)

end Selection
