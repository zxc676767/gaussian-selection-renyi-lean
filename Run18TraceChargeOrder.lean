import Run18TraceChargeCurvature
import Run18SecantBase

/-! Order is preserved by the normalized entropy charge throughout the physical interval. -/
noncomputable section
open Real Set Filter
open scoped Topology
namespace Selection

variable {ι : Type*} {F : Filter ι} {b : ι → ℝ} {u h x t y m s : ℝ}

variable {n : ℕ} {p : Fin (n+1) → ℝ} {j : Fin (n+1)}

variable {r g f : ι → ℝ} {N : ι → ℕ}

variable {a ε : ℝ} {l : ℕ}

theorem tracech18_segment (hx : x ∈ tailcurve18Range n u)
    (hy : y ∈ tailcurve18Range n u) : Icc x y ⊆ tailcurve18Range n u := by
  intro t ht
  exact ⟨hx.1.trans_le ht.1,lt_of_le_of_lt (mul_le_mul_of_nonneg_left
    (mul_le_mul_of_nonneg_left ht.2 (centerlaw18_radius _).le) (Nat.cast_nonneg _)) hy.2⟩

theorem tracech18_increasing [NeZero n] (hu : 0 < u) :
    StrictMonoOn (tailcurve18C n u) (tailcurve18Range n u) := by
  intro x hx y hy hxy
  obtain ⟨t,ht,he⟩ := sec18_mean hxy
    (fun t ht => tracech18_d hu (tracech18_segment hx hy ht))
  have hp : 0 < sec18S (tailcurve18C n u) x y :=
    he.symm ▸ tracech18_up hu (tracech18_segment hx hy (Ioo_subset_Icc_self ht))
  rw [sec18S,lt_div_iff₀ (sub_pos.mpr hxy),zero_mul] at hp
  exact sub_pos.mp hp

end Selection
