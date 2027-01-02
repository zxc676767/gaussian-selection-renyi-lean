import Run18RateFixTilt

/-! Uniform little-oh estimate for the full quadratic coefficient on the window of twice the logarithm of the reciprocal order excess. -/
noncomputable section
open Real Set Filter
open scoped Topology
namespace Selection

variable {ι : Type*} {F : Filter ι} {b : ι → ℝ} {u h x t y m s : ℝ}

variable {n : ℕ} {p : Fin (n+1) → ℝ} {j : Fin (n+1)}

variable {r g f : ι → ℝ} {N : ι → ℕ}

variable {a ε : ℝ} {l : ℕ}

theorem ratefix18_bend (hb : Tendsto b F (𝓝[>] 0))
    (ht : RateFix18 F b (fun i => b i*g i) horizon18Z) :
    RateFix18 F b (fun i => tailtay18B (b i) (g i)) tailtay18C := by
  have h := ((ratefix18_curve hb ht).add (ratefix18_tilt hb ht)).div
    (RateFix18.const F b 2) (by norm_num)
  rw [show (-1:ℝ)/2 + horizon18Z = horizon18Z - 1/2 by ring] at h
  simpa only [tailtay18C,tailtay18B,centererr18W,mul_add] using h

theorem ratefix18_result (hb : Tendsto b F (𝓝[>] 0))
    (hg : ∀ᶠ i in F, |g i| ≤ 2*ratescale18L (b i)) :
    Tendsto (fun i => (tailtay18B (b i) (centerlaw18K (b i)+g i) - tailtay18C) /
      ratescale18R (b i)) F (𝓝 0) :=
  (ratefix18_bend hb (ratefix18_window hb hg)).2

end Selection
