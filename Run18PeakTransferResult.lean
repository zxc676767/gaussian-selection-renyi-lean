import Run18PeakTransferWindow
import Run18PeakTransferGap

/-! Exact Gaussian width with the binary correction has the predicted slope on all shrinking two-label intervals. -/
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

theorem PeakReach18Data.transfer (H : PeakReach18Data P I J b f F m t)
    (hx : Tendsto X F (𝓝 t)) (hy : Tendsto Y F (𝓝 t)) (he : ∀ᶠ k in F, X k < Y k) :
    Tendsto (fun k => sec18S (peakmove18V (P k) (I k) (J k) (b k)) (X k) (Y k))
      F (𝓝 ((log t)^2 * tailtay18C)) :=
  sec18_transfer hx hy (trscale18_shift H.ord) (trscale18_product H.ord (t/2))
    (H.window hx hy he) (fun _ hz => trscale18_result 1 H.pos H.ord hz)
    (fun _ hz => H.gap hz)

end Selection
