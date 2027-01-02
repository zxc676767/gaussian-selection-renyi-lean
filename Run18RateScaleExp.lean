import Run18TailTaylorSegment

/-! Second-order exponential remainder at the center. A parameter on the unit segment is valid also for the zero increment. -/
noncomputable section
open Real Set Filter
open scoped Topology
namespace Selection

variable {ι : Type*} {F : Filter ι} {b : ι → ℝ} {u h x t y m s : ℝ}

variable {n : ℕ} {p : Fin (n+1) → ℝ} {j : Fin (n+1)}

variable {r g f : ι → ℝ} {N : ι → ℕ}

variable {a ε : ℝ} {l : ℕ}

def ratescale18Line (x t : ℝ) := exp (t*x) + (1-t)*x*exp (t*x)

theorem ratescale18_line (x t : ℝ) :
    HasDerivAt (ratescale18Line x) ((1-t)*x^2*exp (t*x)) t := by
  have hd := ((hasDerivAt_id' t).mul_const x).exp
  have hg := ((hasDerivAt_id' t).const_sub 1).mul_const x
  convert hd.add (hg.mul hd) using 1
  ring

theorem ratescale18_exp (x : ℝ) :
    ∃ t ∈ Ioo (0:ℝ) 1, exp x - 1 - x = x^2/2 * exp (t*x) := by
  obtain ⟨t,ht,he⟩ := exists_ratio_hasDerivAt_eq_ratio_slope (ratescale18Line x)
    (fun s => (1-s)*x^2*exp (s*x)) (a:=0) (b:=1) zero_lt_one
    (fun s _ => (ratescale18_line x s).continuousAt.continuousWithinAt)
    (fun s _ => ratescale18_line x s)
    (fun s => s-s^2/2) (fun s => 1-s)
    (fun s _ => (tailtay18_aux s).continuousAt.continuousWithinAt)
    (fun s _ => tailtay18_aux s)
  refine ⟨t,ht,?_⟩
  simp only [ratescale18Line,sub_self,one_mul,zero_mul,add_zero,exp_zero,mul_one] at he
  apply mul_right_cancel₀ (sub_pos.mpr ht.2).ne'
  linarith only [he]

end Selection
