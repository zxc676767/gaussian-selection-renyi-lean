import Run18TailMassBounds
import Run18CenterLawDeficit

/-! Use the exact number of remaining coordinates at the comparison radius, without restrictions on the shape of the law. -/
noncomputable section
open Real Set Filter
open scoped Topology
namespace Selection

variable {ι : Type*} {F : Filter ι} {b : ι → ℝ} {u h x t y m s : ℝ}

variable {n : ℕ} {p : Fin (n+1) → ℝ} {j : Fin (n+1)}

variable {r g f : ι → ℝ} {N : ι → ℕ}

variable {a ε : ℝ} {l : ℕ}

theorem widemass18_bound (hp : Law p) (hu : 0 < u) (he : entropy (1+u) p = h)
    (hn : 0 < n) (j : Fin (n+1)) :
    (1-exp (-(u*h)))/centerlaw18R u ≤
      (1+u-(centerlaw18R u/n)^u)*((1-p j)/centerlaw18R u) + u*(centerlaw18R u/n)^u := by
  have hr := centerlaw18_radius u
  have hn' : 0 < (n:ℝ) := Nat.cast_pos.mpr hn
  have hv := tailmass18_upper hp hu he j (div_pos hr hn')
  rw [Nat.add_sub_cancel] at hv
  rw [div_le_iff₀ hr]
  apply hv.trans_eq
  field_simp
  ring

end Selection
