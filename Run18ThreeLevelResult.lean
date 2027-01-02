import Run18ThreeLevelUnique
import Orbit11Dimension
import Tail18Model

/-! In dimension three, for every order above one and every feasible entropy there is exactly one maximizing shape. Its full permutation orbit is the set of all maximizers. -/
noncomputable section
open Real Set Filter
open scoped Topology
namespace Selection

variable {n k l m : ℕ} {α h u d : ℝ}

variable {p q r : Fin 3 → ℝ} {x y z : ℝ}

theorem threelevel18_result (ha : 1 < α) (hh : h ∈ Icc 0 (log 3)) :
    ∃! p : Fin 3 → ℝ, ThreeLevel18 α h p ∧ Orbit11Opt true α h p ∧
      ∀ q : Fin 3 → ℝ, Orbit11Opt true α h q ↔ ∃ σ : Equiv.Perm (Fin 3), q = p ∘ σ := by
  obtain ⟨r,hr⟩ := orbit11_max_achieved (n:=3) ha (by simpa using hh)
  let p := orbit12Sort r
  have hp : ThreeLevel18 α h p := threelevel18_sort hr.1 hr.2.1
  have hp' : Orbit11Opt true α h p := tail18_permute hr (Tuple.sort (-r))
  refine ⟨p,⟨hp,hp',?_⟩,fun q hq => threelevel18_unique ha hq.1 hp hq.2.1 hp'⟩
  intro q
  constructor
  · intro hq
    have he : orbit12Sort q = p := threelevel18_unique ha (threelevel18_sort hq.1 hq.2.1) hp
      (tail18_permute hq (Tuple.sort (-q))) hp'
    refine ⟨(Tuple.sort (-q)).symm,?_⟩
    rw [← he]
    funext i
    simp only [orbit12Sort,Function.comp_apply,Equiv.apply_symm_apply]
  rintro ⟨σ,rfl⟩
  exact tail18_permute hp' σ

end Selection
