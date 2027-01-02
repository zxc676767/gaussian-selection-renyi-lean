import Run18PeakTransferMass
import Run18PeakMoveWindow

/-! The star discrepancy vanishes after division by the auxiliary interval length, including along displaced inputs. -/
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

theorem PeakReach18Data.gap (H : PeakReach18Data P I J b f F m t)
    (hy : Tendsto Y F (𝓝 t)) :
    Tendsto (fun k => (tailcurve18U 1 (b k) (Y k) -
      peakmove18V (P k) (I k) (J k) (b k) (Y k)) / trscale18J (b k)) F (𝓝 0) := by
  have hl : Tendsto (fun k => b k * log ((n+1:ℕ):ℝ)) F (𝓝 0) := by
    simpa only [zero_mul] using (tendsto_nhdsWithin_iff.mp H.ord).1.mul_const (log ((n+1:ℕ):ℝ))
  have ht := tailcorr18_overlap (N:=fun _ => n+1)
    (Q:=fun k => peakmove18P (P k) (I k) (J k) (b k) (Y k)) (L:=I)
    H.mass H.ord (H.mass_move hy) hl (div_pos centerlaw18_z (by norm_num)) 3
    ((H.law hy).mono fun _ h => ⟨h.1,rfl,h.2⟩)
  apply ht.congr'
  filter_upwards [H.valid,H.law hy] with k h hw
  rw [peakmove18_gap h.2.2.2 hw.1,trscale18J,div_inv_eq_mul,tailcurve18K]
  ring

end Selection
