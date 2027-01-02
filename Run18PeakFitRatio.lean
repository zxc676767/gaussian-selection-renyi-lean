import Run18PeakFitWidth

/-! A ratio of normalized secants for the exact variation. Only the nonvanishing of the physical step is needed in the cancellation. -/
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

theorem peakfit18_ratio (hne : j ≠ i) (hu : 0 < u) (hp : Law p)
    (hh : entropy (1+u) p = h) (hy : Law (peakmove18P p i j u y))
    (he : entropy (1+u) (peakmove18P p i j u y) = s)
    (hxy : p j/centerlaw18R u < y) :
    let x := p j/centerlaw18R u
    let w := p i+p j
    peakslope18S u h s p (peakmove18P p i j u y) =
      centerlaw18D u/(1+u) * ((sec18S (peakmove18V p i j u) x y +
        sec18S (peakch18D u w) x y) / sec18S (peakch18C u w) x y) := by
  dsimp only
  rw [peakslope18S,peakfit18_width hne hu hp hh hy he,peakch18_mass hne hu hp hh hy he,
    sec18S,sec18S,sec18S,← add_div,div_div_div_cancel_right₀ (sub_pos.mpr hxy).ne']
  simp only [div_eq_mul_inv,mul_inv,inv_inv]
  ring

end Selection
