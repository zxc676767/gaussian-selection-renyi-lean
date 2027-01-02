import Run18PeakTransferSmall
import Run18PeakReachLaw
import Run18PeakChargeIdentity

/-! All bounded modifications converging to the original scaled follower have the same limiting normalized mass. -/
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

def peaktrans18H (p : Fin (n+1) → ℝ) (i j : Fin (n+1)) (u y : ℝ) :=
  entropy (1+u) (peakmove18P p i j u y)

theorem PeakReach18Data.mass_move (H : PeakReach18Data P I J b f F m t)
    (hy : Tendsto Y F (𝓝 t)) :
    Tendsto (fun k => centerlaw18M (b k)
      (peaktrans18H (P k) (I k) (J k) (b k) (Y k))) F (𝓝 m) := by
  have hl := peaktrans18_small H.pos H.ord H.total H.second hy
  have he := ((((tendsto_nhdsWithin_iff.mp H.ord).1.const_add 1).div
    (centerlaw18_d H.ord) centerlaw18_pos.ne').mul hl).add H.norm
  rw [mul_zero,zero_add] at he
  apply he.congr'
  filter_upwards [H.valid,H.law hy,(tendsto_nhdsWithin_iff.mp H.ord).2] with k hv hw hu
  exact (eq_sub_iff_add_eq.mp
    (peakch18_mass hv.2.2.2 hu hv.1 hv.2.1 hw.1 rfl).symm)

end Selection
