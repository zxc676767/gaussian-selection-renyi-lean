import Run18TraceLawResult
import Run18TraceChargeCurvature
import Run18TraceScaleDerivative
import Run18TraceScaleShift
import Run18SecantWindow

/-! A secant window for the centered objective on any fixed positive mass interval. -/
noncomputable section
open Real Set Filter
open scoped Topology
namespace Selection

variable {ι : Type*} {F : Filter ι} {b : ι → ℝ} {u h x t y m s : ℝ}

variable {n : ℕ} {p : Fin (n+1) → ℝ} {j : Fin (n+1)}

variable {r g f : ι → ℝ} {N : ι → ℕ}

variable {a ε : ℝ} {l : ℕ}

theorem trtrans18_window (n : ℕ) [NeZero n] (hu : 0 < u) (hu' : u ≤ 1)
    (hk : 0 < centerlaw18K u) (hx : 0 < x)
    (hr : Icc x y ⊆ tailcurve18Range n u) (hat : a < t)
    (ha : x ≤ a-trscale18J u) (ht : t+trscale18J u ≤ y) :
    Sec18Window (tailcurve18V n u) (tailcurve18U n u) (trscale18R n u)
      (trscale18B x u) a t (trscale18J u) := by
  refine sec18_window
    (B:=fun z => tailcurve18D u * tailcurve18C n u z)
    (G:=fun z => tailcurve18D u * tracech18G n u z)
    (T:=fun z => tailcurve18D u * tracech18T n u z)
    hat (trscale18_pos hk) (Icc_subset_Icc ha ht)
    ((tailcurve18_concave n u).subset hr (convex_Icc x y)) rfl ?_ ?_ ?_ ?_ ?_ ?_
  · exact mul_nonneg (abs_nonneg _) (by positivity)
  · exact fun _ hz => (tracech18_d hu (hr hz)).const_mul _
  · exact fun _ hz => (tracech18_dd (hr hz)).const_mul _
  · exact fun _ hz => tracech18_scaled hu hu' (hr hz) hx hz.1 _
  · exact fun _ hz => tailcurve18_above (hr hz)
  · exact fun _ hz => trscale18_d hu (hr hz)

end Selection
