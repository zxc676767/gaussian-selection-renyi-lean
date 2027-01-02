import Run18PeakChargeIdentity

/-! Inverting a positive increment of the normalized mass is equivalent to the prescribed change in the two-label charge. -/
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

def peakreach18Inc (u h s : ℝ) :=
  (centerlaw18M u s-centerlaw18M u h)*centerlaw18D u/(1+u)

theorem peakreach18_exact (hne : j ≠ i) (hu : 0 < u) (hd : 0 < centerlaw18D u)
    (hp : Law p) (hh : entropy (1+u) p = h) (hy : Law (peakmove18P p i j u y))
    (he : peakch18C u (p i+p j) y - peakch18C u (p i+p j) (p j/centerlaw18R u) =
      peakreach18Inc u h s) : entropy (1+u) (peakmove18P p i j u y) = s := by
  apply (centerlaw18_mono hu hd).injective
  have ha := peakch18_mass hne hu hp hh hy rfl
  rw [he,peakreach18Inc] at ha
  have hb : (1+u)/centerlaw18D u *
      ((centerlaw18M u s-centerlaw18M u h)*centerlaw18D u/(1+u)) =
      centerlaw18M u s - centerlaw18M u h := by
    field_simp
    ring
  rw [hb] at ha
  linarith only [ha]

theorem peakreach18_inc (hb : Tendsto b F (𝓝[>] 0))
    (hf : Tendsto (fun k => centerlaw18M (b k) (f k)) F (𝓝 m))
    (hg : Tendsto (fun k => centerlaw18M (b k) (g k)) F (𝓝 m))
    (he : ∀ᶠ k in F, f k < g k) :
    Tendsto (fun k => peakreach18Inc (b k) (f k) (g k)) F (𝓝 0) ∧
      ∀ᶠ k in F, 0 < peakreach18Inc (b k) (f k) (g k) := by
  constructor
  · have hl := ((hg.sub hf).mul (centerlaw18_d hb)).div
      ((tendsto_nhdsWithin_iff.mp hb).1.const_add 1) (by norm_num)
    rw [sub_self,zero_mul,zero_div] at hl
    exact hl
  filter_upwards [(tendsto_nhdsWithin_iff.mp hb).2,centerlaw18_d_pos hb,he] with k hu hd hh
  exact div_pos (mul_pos (sub_pos.mpr (centerlaw18_mono hu hd hh)) hd)
    (add_pos zero_lt_one hu)

end Selection
