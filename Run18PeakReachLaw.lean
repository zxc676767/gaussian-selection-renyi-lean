import Run18PeakReachFrame

/-! A modification of the chosen follower with the same positive scaled limit eventually stays on the simplex, with a strict majority at the original leader. -/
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

theorem PeakReach18Data.head (H : PeakReach18Data P I J b f F m t)
    (hy : Tendsto Y F (𝓝 t)) :
    ∀ᶠ k in F, 1/2 < peakreach18W P I J k - centerlaw18R (b k)*Y k := by
  have he := H.total.sub ((centerlaw18_zero H.ord).mul hy)
  rw [zero_mul,sub_zero] at he
  exact he.eventually (lt_mem_nhds (by norm_num))

theorem PeakReach18Data.law (H : PeakReach18Data P I J b f F m t)
    (hy : Tendsto Y F (𝓝 t)) :
    ∀ᶠ k in F, Law (peakmove18P (P k) (I k) (J k) (b k) (Y k)) ∧
      ∀ l, peakmove18P (P k) (I k) (J k) (b k) (Y k) l ≤
        peakmove18P (P k) (I k) (J k) (b k) (Y k) (I k) := by
  filter_upwards [H.valid,H.head hy,hy.eventually (lt_mem_nhds H.pos)] with k h hh hp
  exact peakmove18_leader h.2.2.2 h.1 (le_of_lt hp) (le_of_lt hh)

end Selection
