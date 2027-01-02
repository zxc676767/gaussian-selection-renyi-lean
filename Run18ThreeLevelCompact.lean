import Run18ThreeLevelOrder

/-! On every closed interval of leading probabilities the sorted entropy fiber is compact. Width attains a minimum on every nonempty segment. -/
noncomputable section
open Real Set Filter
open scoped Topology
namespace Selection

variable {n k l m : ℕ} {α h u d : ℝ}

variable {p q r : Fin 3 → ℝ} {x y z : ℝ}

def threelevel18Band (α h x y : ℝ) : Set (Fin 3 → ℝ) :=
  {p | ThreeLevel18 α h p ∧ p 0 ∈ Icc x y}

theorem threelevel18_compact (ha : 1 < α) (h x y : ℝ) :
    IsCompact (threelevel18Band α h x y) := by
  have he : threelevel18Band α h x y = {p : Fin 3 → ℝ | Law p ∧ entropy α p = h} ∩
      ({p | p 1 ≤ p 0} ∩ {p | p 2 ≤ p 1} ∩ {p | p 0 ∈ Icc x y}) := by
    ext p
    simp only [threelevel18Band,ThreeLevel18,mem_inter_iff,mem_setOf_eq,and_assoc]
  rw [he]
  have hc (i : Fin 3) : Continuous (fun r : Fin 3 → ℝ => r i) := continuous_apply i
  exact (entropy_fiber_compact 3 ha h).inter_right
    (((isClosed_le (hc 1) (hc 0)).inter (isClosed_le (hc 2) (hc 1))).inter
      ((isClosed_Icc (a:=x) (b:=y)).preimage (hc 0)))

theorem threelevel18_minimum (ha : 1 < α) (hp : ThreeLevel18 α h p) (hy : p 0 ≤ y) :
    ∃ r ∈ threelevel18Band α h (p 0) y, IsMinOn gaussianWidth (threelevel18Band α h (p 0) y) r := by
  apply (threelevel18_compact ha h (p 0) y).exists_isMinOn ⟨p,hp,le_rfl,hy⟩
  intro q hq
  exact (gaussianWidth_continuous _ _ hq.1.1).mono (fun _ h' => h'.1.1)

end Selection
