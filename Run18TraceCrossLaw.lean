import Run18TraceChartExact
import Run18TailWidthPath
import Run18RungBase

/-! Exact conversion to the previously established limit theorem for Gaussian widths. -/
noncomputable section
open Real Set Filter
open scoped Topology
namespace Selection

variable {ι : Type*} {F : Filter ι} {b : ι → ℝ} {u h x t y m s : ℝ}

variable {n : ℕ} {p : Fin (n+1) → ℝ} {j : Fin (n+1)}

variable {r g f : ι → ℝ} {N : ι → ℕ}

variable {a ε : ℝ} {l : ℕ}

def trcross18P (n : ℕ) (u h : ℝ) := tailcurve18P n u (trchart18Y n u h)

theorem trcross18_delete (n : ℕ) (u h : ℝ) :
    tailwidth18Y (trcross18P n u h) 0 u = fun _ => trchart18Y n u h := by
  funext i
  simp only [tailwidth18Y,trcross18P,tailmass18Delete,Fin.zero_succAbove,tailcurve18_succ,
    mul_div_cancel_left₀ _ (centerlaw18_radius _).ne']

theorem trcross18_width (n : ℕ) [NeZero n] (hu : 0 < u) (hh : h ∈ Ioo 0 (log 2)) :
    tailwidth18Z (trcross18P n u h) u h = tailcurve18Z n u h := by
  obtain ⟨hy,he⟩ := trchart18_exact n hu hh
  rw [tailwidth18Z,trcross18P,tailcurve18_width hu hh hy he,tailcurve18Z,
    tailcurve18D,tailcurve18K,mul_sub,mul_assoc]

theorem trcross18_cost (n : ℕ) [NeZero n] (m : ℝ) :
    shiftpair18Cost (fun _ : Fin n => m/(n:ℝ)) = m*(rung18P m n+1) := by
  have hn : (n:ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (NeZero.ne n)
  rw [shiftpair18Cost,Finset.sum_const,Finset.card_univ,Fintype.card_fin,nsmul_eq_mul,
    shiftpair18F,←mul_assoc,mul_div_cancel₀ _ hn,rung18P]

end Selection
