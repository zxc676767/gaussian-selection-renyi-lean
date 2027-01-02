import Run18TraceChartOrder
import Run18SecantBase

/-! An identity for the genuine centered width secant with respect to the normalized entropy variable. -/
noncomputable section
open Real Set Filter
open scoped Topology
namespace Selection

variable {ι : Type*} {F : Filter ι} {b : ι → ℝ} {u h x t y m s : ℝ}

variable {n : ℕ} {p : Fin (n+1) → ℝ} {j : Fin (n+1)}

variable {r g f : ι → ℝ} {N : ι → ℕ}

variable {a ε : ℝ} {l : ℕ}

def trchart18S (n : ℕ) (u x y : ℝ) :=
  (tailcurve18Z n u y-tailcurve18Z n u x)/(centerlaw18M u y-centerlaw18M u x)

theorem trchart18_ratio (n : ℕ) [NeZero n] (hu : 0 < u)
    (hx : x ∈ Ioo 0 (log 2)) (hy : y ∈ Ioo 0 (log 2)) (hxy : x < y) :
    trchart18S n u x y = (centerlaw18D u/(1+u)) *
      (sec18S (tailcurve18V n u) (trchart18Y n u x) (trchart18Y n u y) /
       sec18S (tailcurve18C n u) (trchart18Y n u x) (trchart18Y n u y)) := by
  have hn : (n:ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (NeZero.ne n)
  have hs := sub_pos.mpr (trchart18_increasing n hu hx hy hxy)
  obtain ⟨hm,hv⟩ := trchart18_values n hu hx
  obtain ⟨hm',hv'⟩ := trchart18_values n hu hy
  rw [trchart18S,hm,hm',hv,hv',←mul_sub,←mul_sub,mul_assoc (n:ℝ),
    mul_div_mul_left _ _ hn,sec18S,sec18S,div_div_div_cancel_right₀ hs.ne']
  simp only [div_eq_mul_inv,mul_inv,inv_inv]
  ring

end Selection
