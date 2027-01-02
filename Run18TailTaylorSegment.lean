import Run18CenterErrorDefect

/-! Parametrize both directions by one segment. No division by the
increment is needed in the second-order expansion. -/
noncomputable section
open Real Set Filter
open scoped Topology
namespace Selection

variable {ι : Type*} {F : Filter ι} {b : ι → ℝ} {u h x t : ℝ}

theorem tailtay18_pos (hx : 0 < x) (hh : 0 < x+h) (ht : t ∈ Icc (0:ℝ) 1) :
    0 < x+t*h := by
  rcases lt_or_eq_of_le ht.2 with ht'|ht'
  · linarith only [mul_pos (sub_pos.mpr ht') hx,mul_nonneg ht.1 hh.le]
  simpa only [ht',one_mul] using hh

def tailtay18Line (u x h t : ℝ) :=
  centererr18D u (x+t*h) + (1-t)*h*centererr18V u (x+t*h)

theorem tailtay18_line (u : ℝ) (hx : 0 < x) (hh : 0 < x+h) (ht : t ∈ Icc (0:ℝ) 1) :
    HasDerivAt (tailtay18Line u x h) ((1-t)*h^2*centererr18W u (x+t*h)) t := by
  have hp := tailtay18_pos hx hh ht
  have hc : HasDerivAt (fun s : ℝ => x+s*h) h t := by
    simpa only [one_mul] using ((hasDerivAt_id' t).mul_const h).const_add x
  have hd := (centererr18_d u hp).comp t hc
  have hv := (centererr18_dd u hp).comp t hc
  have hg := ((hasDerivAt_id' t).const_sub 1).mul_const h
  convert hd.add (hg.mul hv) using 1
  simp only [Function.comp_apply]
  ring

theorem tailtay18_aux (t : ℝ) :
    HasDerivAt (fun s : ℝ => s-s^2/2) (1-t) t := by
  convert (hasDerivAt_id' t).sub (((hasDerivAt_id' t).pow 2).div_const 2) using 1
  norm_num

end Selection
