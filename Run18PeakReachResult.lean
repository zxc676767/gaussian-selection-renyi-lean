import Run18PeakReachLaw
import Run18PeakReachPath
import Run18PeakReachChange

/-! Lift a strictly larger entropy on the same limiting mass scale by adjusting just two labels. The scaled follower has the same positive limit after the lift. -/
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

theorem PeakReach18Data.reach (H : PeakReach18Data P I J b f F m t)
    (hg : Tendsto (fun k => centerlaw18M (b k) (g k)) F (𝓝 m))
    (he : ∀ᶠ k in F, f k < g k) :
    ∃ Y : ι → ℝ, Tendsto Y F (𝓝 t) ∧ ∀ᶠ k in F,
      P k (J k)/centerlaw18R (b k) < Y k ∧
      Law (peakmove18P (P k) (I k) (J k) (b k) (Y k)) ∧
      entropy (1+b k) (peakmove18P (P k) (I k) (J k) (b k) (Y k)) = g k := by
  obtain ⟨hd,hp⟩ := peakreach18_inc H.ord H.norm hg he
  obtain ⟨Y,hy,hh⟩ := peakreach18_path H.pos H.ord H.total H.second hd hp
  refine ⟨Y,hy,?_⟩
  filter_upwards [H.valid,H.law hy,hh,(tendsto_nhdsWithin_iff.mp H.ord).2,
    centerlaw18_d_pos H.ord] with k h hv hw hu hs
  exact ⟨hw.1,hv.1,peakreach18_exact h.2.2.2 hu hs h.1 h.2.1 hv.1 hw.2⟩

end Selection
