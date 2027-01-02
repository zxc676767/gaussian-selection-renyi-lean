import Run18PeakChargeError

/-! The difference of exact and binary charge secants remains negligible after the full divergent centering factor. -/
noncomputable section
open Real Set Filter
open scoped Topology
namespace Selection

variable {ι : Type*} {F : Filter ι} {b : ι → ℝ} {u h x t y m s : ℝ}

variable {n : ℕ} {p : Fin (n+1) → ℝ} {j : Fin (n+1)}

variable {r g f : ι → ℝ} {N : ι → ℕ}

variable {a ε : ℝ} {l : ℕ}

variable {i : Fin (n+1)} {P : ι → Fin (n+1) → ℝ} {I J : ι → Fin (n+1)}
variable {w d : ℝ} {W X Y : ι → ℝ}

def peakch18D (u w z : ℝ) := tailcurve18D u * (tailcurve18C 1 u z - peakch18C u w z)

theorem peakch18_result (ht : 0 < t) (hb : Tendsto b F (𝓝[>] 0))
    (hw : Tendsto W F (𝓝 1)) (hl : ∀ᶠ k in F, W k ≤ 1)
    (hd : Tendsto (fun k => (1-W k)/centerlaw18R (b k)) F (𝓝 d))
    (hx : Tendsto X F (𝓝 t)) (hy : Tendsto Y F (𝓝 t)) (he : ∀ᶠ k in F, X k < Y k) :
    Tendsto (fun k => sec18S (peakch18D (b k) (W k)) (X k) (Y k)) F (𝓝 0) := by
  refine sec18_smooth (R:=fun k => peakch18E (b k) (W k)) hx hy he ?_
    (fun _ hv => peakch18_error ht hb hw hl hd hv)
  filter_upwards [(tendsto_nhdsWithin_iff.mp hb).2,hl,peakch18_interval ht hb hw hx hy]
    with k hu hh hk
  intro z hz
  obtain ⟨hp,hz'⟩ := hk z hz
  have hf := ((peakch18_d hu hp (hz'.trans_le hh)).sub
    (peakch18_d hu hp hz')).const_mul (tailcurve18D (b k))
  rw [peakch18_one] at hf
  exact hf

end Selection
