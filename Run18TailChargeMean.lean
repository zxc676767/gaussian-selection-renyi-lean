import Run18TailChargeTop

/-! The remainder can be compared to the square of the deleted
mass with a single intermediate point. -/
noncomputable section
open Real Set Filter
open scoped Topology
namespace Selection

variable {ι : Type*} {F : Filter ι} {b : ι → ℝ} {u h x t y m s : ℝ}

variable {n : ℕ} {p : Fin (n+1) → ℝ} {j : Fin (n+1)}

theorem tailcharge18_deriv (u : ℝ) (ht : 0 < t) :
    HasDerivAt (tailcharge18A u) ((1+u)*(t^u-1)) t := by
  have hd := Real.hasDerivAt_rpow_const (x:=t) (p:=1+u) (Or.inl ht.ne')
  rw [show 1+u-1=u by ring] at hd
  convert (hd.sub_const 1).add (((hasDerivAt_id' t).const_sub 1).const_mul (1+u)) using 1
  ring

theorem tailcharge18_sq (t : ℝ) :
    HasDerivAt (fun z : ℝ => (1-z)^2) (-2*(1-t)) t := by
  convert ((hasDerivAt_id' t).const_sub 1).pow 2 using 1
  norm_num

theorem tailcharge18_mean (u : ℝ) (hx : 0 < x) (hy : x < 1) :
    ∃ t ∈ Ioo x 1, 2*(1-t)*tailcharge18A u x = (1-x)^2*(1+u)*(1-t^u) := by
  obtain ⟨t,ht,he⟩ := exists_ratio_hasDerivAt_eq_ratio_slope (tailcharge18A u)
    (fun t => (1+u)*(t^u-1)) hy
    (fun z hz => (tailcharge18_deriv u (hx.trans_le hz.1)).continuousAt.continuousWithinAt)
    (fun z hz => tailcharge18_deriv u (hx.trans hz.1))
    (fun z => (1-z)^2) (fun z => -2*(1-z))
    (fun z _ => (tailcharge18_sq z).continuousAt.continuousWithinAt)
    (fun z _ => tailcharge18_sq z)
  refine ⟨t,ht,?_⟩
  rw [tailcharge18_one] at he
  linarith only [he]

end Selection
