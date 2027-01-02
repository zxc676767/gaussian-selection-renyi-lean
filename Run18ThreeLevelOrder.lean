import Run18ThreeLevelBase

/-! Increasing the top coordinate strictly raises the last coordinate and lowers the middle one. An interior point of a ternary level segment therefore has three distinct positive masses. -/
noncomputable section
open Real Set Filter
open scoped Topology
namespace Selection

variable {n k l m : ℕ} {α h u d : ℝ}

variable {p q r : Fin 3 → ℝ} {x y z : ℝ}

theorem ThreeLevel18.inject (hp : ThreeLevel18 α h p) (hq : ThreeLevel18 α h q)
    (ha : 1 < α) (hx : p 0 = q 0) : p = q := by
  rcases le_total (q 2) (p 2) with h'|h'
  · exact hp.rigid hq ha hx.le h'
  exact (hq.rigid hp ha hx.ge h').symm

theorem ThreeLevel18.order (hp : ThreeLevel18 α h p) (hq : ThreeLevel18 α h q)
    (ha : 1 < α) (hx : p 0 < q 0) : p 2 < q 2 ∧ q 1 < p 1 := by
  have hz : p 2 < q 2 := by
    by_contra! h'
    exact hx.ne (congrFun (hp.rigid hq ha hx.le h') 0)
  exact ⟨hz,by linarith only [hz,hx,hp.total,hq.total]⟩

theorem ThreeLevel18.interior (hp : ThreeLevel18 α h p) (hq : ThreeLevel18 α h q)
    (hr : ThreeLevel18 α h r) (ha : 1 < α) (hu : p 0 < r 0) (hv : r 0 < q 0) :
    0 < r 2 ∧ r 2 < r 1 ∧ r 1 < r 0 := by
  obtain ⟨hz,hb⟩ := hp.order hr ha hu
  obtain ⟨hz',hb'⟩ := hr.order hq ha hv
  exact ⟨(hp.1.1 2).trans_lt hz,hz'.trans (hq.2.2.2.trans_lt hb'),
    hb.trans (hp.2.2.1.trans_lt hu)⟩

end Selection
