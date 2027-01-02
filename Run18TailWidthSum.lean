import Run18TailWidthBase

/-! Summation commutes with the affine operations defining the
scaled one-coordinate contribution. -/
noncomputable section
open Real Set Filter
open scoped Topology
namespace Selection

variable {ι : Type*} {F : Filter ι} {b : ι → ℝ} {u h x t y m s : ℝ}

variable {n : ℕ} {p : Fin (n+1) → ℝ} {j : Fin (n+1)}

variable {r g f : ι → ℝ} {N : ι → ℕ}

variable {P : ∀ i, Fin (N i+1) → ℝ} {J : ∀ i, Fin (N i+1)}

variable {a ε : ℝ}

theorem tailwidth18_sum (hp : Law p) (j : Fin (n+1)) (u : ℝ) :
    (∑ k, tailcost18U u (tailwidth18Y p j u k)) =
      (√(centerlaw18K u))^3 * (star18Cost p j / centerlaw18R u -
        centererr18R u * ((∑ k, tailcost18C u (tailwidth18Y p j u k)) / (1+u))) := by
  unfold tailcost18U
  rw [←Finset.mul_sum,Finset.sum_sub_distrib,←Finset.sum_div,tailwidth18_binary hp,
    ←Finset.mul_sum,←Finset.sum_div]

theorem tailwidth18_box (hp : Law p) (ht : 1-p j ≤ s*centerlaw18R u) :
    ∀ k, tailwidth18Y p j u k ∈ Icc (0:ℝ) s := by
  have hh := tailmass18_delete hp j (centerlaw18_radius u)
  intro k
  refine ⟨hh.1 k,?_⟩
  have hl := Finset.single_le_sum (f := tailmass18Delete p j (centerlaw18R u))
    (fun i _ => hh.1 i) (Finset.mem_univ k)
  rw [hh.2] at hl
  exact hl.trans ((div_le_iff₀ (centerlaw18_radius _)).mpr ht)

end Selection
