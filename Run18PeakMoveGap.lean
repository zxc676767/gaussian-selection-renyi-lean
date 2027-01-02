import Run18PeakMoveConcave
import Run18TraceTransferWindow

/-! The gap from the smooth binary comparison is exactly the normalized star error, even with arbitrary frozen followers. -/
noncomputable section
open Real Set Filter
open scoped Topology
namespace Selection

variable {ι : Type*} {F : Filter ι} {b : ι → ℝ} {u h x t y m s : ℝ}

variable {n : ℕ} {p : Fin (n+1) → ℝ} {j : Fin (n+1)}

variable {r g f : ι → ℝ} {N : ι → ℕ}

variable {a ε : ℝ} {l : ℕ}

variable {i : Fin (n+1)} {P : ι → Fin (n+1) → ℝ} {I J : ι → Fin (n+1)}

theorem peakmove18_gap (hne : j ≠ i) (hw : Law (peakmove18P p i j u y)) :
    tailcurve18U 1 u y - peakmove18V p i j u y =
      tailcurve18K u * ((star18Cost (peakmove18P p i j u y) i -
        gaussianWidth (peakmove18P p i j u y)) / centerlaw18R u) := by
  have he := peakmove18_erase hne p u y quant18W
  have hs : star18Cost (peakmove18P p i j u y) i =
      quant18W (centerlaw18R u*y) + peakmove18Other p i j quant18W := by
    rw [star18_erase hw]
    exact he
  rw [tailcurve18U,peakmove18V,peakmove18A,hs]
  ring

theorem peakmove18_above (hne : j ≠ i) (hw : Law (peakmove18P p i j u y))
    (hh : 0 < peakmove18P p i j u y i) : peakmove18V p i j u y ≤ tailcurve18U 1 u y := by
  apply sub_nonneg.mp
  rw [peakmove18_gap hne hw]
  exact mul_nonneg (tailcurve18_K_nonneg _) (div_nonneg
    (sub_nonneg.mpr (star18_upper hw hh)) (centerlaw18_radius _).le)

end Selection
