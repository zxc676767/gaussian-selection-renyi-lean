import Run18TailChargePath
import Run18CenterErrorDefect

/-! Exact isolation of the entropy correction and its small scale
in the normalized width. -/
noncomputable section
open Real Set Filter
open scoped Topology
namespace Selection

variable {ι : Type*} {F : Filter ι} {b : ι → ℝ} {u h x t y m s : ℝ}

variable {n : ℕ} {p : Fin (n+1) → ℝ} {j : Fin (n+1)}

variable {r g f : ι → ℝ} {N : ι → ℕ}

variable {P : ∀ i, Fin (N i+1) → ℝ} {J : ∀ i, Fin (N i+1)}

def tailcorr18C (u d : ℝ) :=
  (√(centerlaw18K u))^3 * (centererr18R u * (d/(1+u)))

theorem tailcorr18_identity (hu : 0 < u) (hk : 0 < centerlaw18K u) (d : ℝ) :
    tailcorr18C u d / (centerlaw18K u * centerlaw18R u) =
    (centererr18R u / √(centerlaw18K u)) * (u*centerlaw18K u) *
      (d / (u*centerlaw18R u)) / (1+u) := by
  have hr := centerlaw18_radius u
  have hs : 0 < √(centerlaw18K u) := sqrt_pos.mpr hk
  have hh : (√(centerlaw18K u))^3 = centerlaw18K u * √(centerlaw18K u) := by
    rw [pow_succ _ 2,sq_sqrt hk.le]
  rw [tailcorr18C,hh]
  field_simp
  linear_combination (centerlaw18K u * centererr18R u * d * u * centerlaw18R u * (1+u)) *
    (sq_sqrt hk.le)

theorem tailcorr18_ratio (hk : 0 < centerlaw18K u) (d : ℝ) (q : ℕ) :
    tailcorr18C u d / (centerlaw18K u * centerlaw18R u) *
      ((centerlaw18K u)^(q+1) * centerlaw18R u) =
      (centerlaw18K u)^q * tailcorr18C u d := by
  have hr := centerlaw18_radius u
  rw [pow_succ]
  field_simp
  ring

end Selection
