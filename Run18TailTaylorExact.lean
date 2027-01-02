import Run18TailTaylorSegment

/-! An exact remainder at a point on the open parameter segment,
including zero and negative increments. -/
noncomputable section
open Real Set Filter
open scoped Topology
namespace Selection

variable {ι : Type*} {F : Filter ι} {b : ι → ℝ} {u h x t : ℝ}


theorem tailtay18_exact (u : ℝ) (hx : 0 < x) (hh : 0 < x+h) :
    ∃ c ∈ Ioo (0:ℝ) 1, centererr18D u (x+h) = centererr18D u x +
      h*centererr18V u x + h^2/2 * centererr18W u (x+c*h) := by
  obtain ⟨c,hc,he⟩ := exists_ratio_hasDerivAt_eq_ratio_slope (tailtay18Line u x h)
    (fun s => (1-s)*h^2*centererr18W u (x+s*h)) (a:=0) (b:=1) zero_lt_one
    (fun s hs => (tailtay18_line u hx hh hs).continuousAt.continuousWithinAt)
    (fun s hs => tailtay18_line u hx hh (Ioo_subset_Icc_self hs))
    (fun s => s-s^2/2) (fun s => 1-s)
    (fun s _ => (tailtay18_aux s).continuousAt.continuousWithinAt)
    (fun s _ => tailtay18_aux s)
  refine ⟨c,hc,?_⟩
  simp only [tailtay18Line,sub_self,one_mul,zero_mul,add_zero] at he
  apply mul_right_cancel₀ (sub_pos.mpr hc.2).ne'
  linarith only [he]

end Selection
