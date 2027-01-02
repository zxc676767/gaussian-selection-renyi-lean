import Run18TraceChartBase
import Run18TraceLawProfile

/-! Exact chart identities, valid throughout the entropy interval below log two. -/
noncomputable section
open Real Set Filter
open scoped Topology
namespace Selection

variable {ι : Type*} {F : Filter ι} {b : ι → ℝ} {u h x t y m s : ℝ}

variable {n : ℕ} {p : Fin (n+1) → ℝ} {j : Fin (n+1)}

variable {r g f : ι → ℝ} {N : ι → ℕ}

variable {a ε : ℝ} {l : ℕ}

theorem trchart18_eq (n : ℕ) [NeZero n] (u h : ℝ) :
    tailcurve18P n u (trchart18Y n u h) =
      recovertail18P (trchart18Q n) (trchart18X n u h) := by
  funext i
  cases i using Fin.cases with
  | zero => rw [tailcurve18_zero,trchart18_sum,recovertail18_zero]
  | succ i => rw [tailcurve18_succ,trchart18_unit,recovertail18_succ,trchart18Q,div_eq_mul_inv]

theorem trchart18_exact (n : ℕ) [NeZero n] (hu : 0 < u) (hh : h ∈ Ioo 0 (log 2)) :
    trchart18Y n u h ∈ tailcurve18Range n u ∧
      entropy (1+u) (tailcurve18P n u (trchart18Y n u h)) = h := by
  obtain ⟨hx,he⟩ := recovertail18_spec (trchart18_law n) (lt_add_of_pos_right _ hu) hh
  refine ⟨⟨div_pos (div_pos hx.1 (centerlaw18_radius _))
    (Nat.cast_pos.mpr (NeZero.pos n)),?_⟩,?_⟩
  · rw [trchart18_sum]
    exact hx.2
  rw [trchart18_eq]
  exact he

theorem trchart18_values (n : ℕ) [NeZero n] (hu : 0 < u) (hh : h ∈ Ioo 0 (log 2)) :
    centerlaw18M u h =
      ((n:ℝ)*((1+u)/centerlaw18D u))*tailcurve18C n u (trchart18Y n u h) ∧
    tailcurve18Z n u h = (n:ℝ)*tailcurve18V n u (trchart18Y n u h) := by
  obtain ⟨hy,he⟩ := trchart18_exact n hu hh
  exact ⟨tailcurve18_mass hu hy he,tailcurve18_value hu hh hy he⟩

end Selection
