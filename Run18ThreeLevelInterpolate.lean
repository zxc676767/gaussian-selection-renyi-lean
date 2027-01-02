import Run18ThreeLevelBracket

/-! Every intermediate value of the top probability is attained, with its lower mass strictly between the endpoint lower masses. -/
noncomputable section
open Real Set Filter
open scoped Topology
namespace Selection

variable {n k l m : ℕ} {α h u d : ℝ}

variable {p q r : Fin 3 → ℝ} {x y z : ℝ}

theorem threelevel18_interpolate (ha : 1 < α) (hp : ThreeLevel18 α h p) (hq : ThreeLevel18 α h q)
    (hx : x ∈ Ioo (p 0) (q 0)) :
    ∃ r : Fin 3 → ℝ, ThreeLevel18 α h r ∧ r 0 = x ∧ r 2 ∈ Ioo (p 2) (q 2) := by
  obtain ⟨hu,hv⟩ := threelevel18_bracket ha hp hq hx
  have hz := (hp.order hq ha (hx.1.trans hx.2)).1
  obtain ⟨z,hz',he⟩ := intermediate_value_Ioo' hz.le (threelevel18_cont ha x).continuousOn
    (show exp ((1-α)*h) ∈ Ioo (threelevel18P α x (q 2)) (threelevel18P α x (p 2)) from ⟨hu,hv⟩)
  let r : Fin 3 → ℝ := ![x,1-x-z,z]
  have hx' : 0 ≤ x := (hp.1.1 0).trans hx.1.le
  have hy : 0 ≤ 1-x-z := by linarith only [hq.total,hq.1.1 1,hx.2,hz'.2]
  have hz₀ : 0 ≤ z := (hp.1.1 2).trans hz'.1.le
  have hl : Law r := by
    constructor
    · intro i
      fin_cases i
      · exact hx'
      · exact hy
      exact hz₀
    rw [Fin.sum_univ_three]
    change x + (1-x-z) + z = 1
    ring
  refine ⟨r,⟨hl,(entropy_fiber_eq_power hl ha h).mpr ?_,?_,?_⟩,rfl,hz'⟩
  · rw [Fin.sum_univ_three]
    exact he
  · change 1-x-z ≤ x
    linarith only [hp.total,hp.2.2.1,hx.1,hz'.1]
  change z ≤ 1-x-z
  linarith only [hq.total,hq.2.2.2,hx.2,hz'.2]

end Selection
