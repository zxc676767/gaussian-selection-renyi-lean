import Run18MassListBlock

/-! At each entropy anchor the two entries are the same uniform distribution padded by zeros, with its true uniform cost. -/
noncomputable section
open Real Set Filter
open scoped Topology
namespace Selection

variable {n k l m : ℕ} {α h u d : ℝ}

open MeasureTheory ProbabilityTheory
variable {x y a b : ℝ} {f w : ℝ → ℝ}
variable {r j : ℕ} {p : Fin n → ℝ}

theorem masslist18_uniform (ha : 1 < α) (hm : 0 < m)
    (hh : h = log (1+(m:ℝ))) (right : Bool) :
    masslist18P n right m α h = orbit11Uniform n (m+1) ∧
      masslist18C right m α h = orbit11UniformWidth (m+1) ∧
      IntegrableOn (masscost18L (masscost18F m) (masslist18M right m α h)) (Ioi 0) := by
  have he : masslist18M right m α h = masscut18U m := by
    rw [masslist18M,hh]
    split
    · exact (masscut18_result ha hm).2
    exact (masscut18_result ha hm).1
  have hv : ((↑(m+1:ℕ)):ℝ)⁻¹ = masscut18U m := by
    rw [masscut18U,Nat.cast_add,Nat.cast_one,add_comm (m:ℝ),one_div]
  have hw := masscost18_result hm 0
  rw [masscut18_zero,masscost18_origin,Nat.add_comm 1 m] at hw
  refine ⟨?_,by rw [masslist18C,he,hw.2],by rw [he]; exact hw.1⟩
  ext i
  simp only [masslist18P,he,masslist18_flat hm,orbit11Uniform,hv]
  cases right <;> simp only [Bool.false_eq_true,if_false,if_true,rankedMass]
    <;> split_ifs <;> first | rfl | omega

end Selection
