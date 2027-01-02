import Run18PeakChargeResult
import Run18PeakChargeIdentity
import Run18PeakSlopeBound
import Run18PeakMoveConcave

/-! Replace the binary correction by the exact charge without subtracting two unbounded secants. -/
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

theorem peakfit18_width (hne : j ≠ i) (hu : 0 < u) (hp : Law p)
    (hh : entropy (1+u) p = h) (hy : Law (peakmove18P p i j u y))
    (he : entropy (1+u) (peakmove18P p i j u y) = s) :
    let x := p j / centerlaw18R u
    let V := peakmove18V p i j u
    let D := peakch18D u (p i+p j)
    peakslope18Z u s (peakmove18P p i j u y) - peakslope18Z u h p =
      (V y-V x) + (D y-D x) := by
  dsimp only
  have h1 := peakch18_change hne hu hp hh hy he
  unfold peakslope18Z peakmove18V peakmove18A peakch18D
  rw [peakmove18_eq]
  linear_combination -(tailcurve18D u)*h1

end Selection
