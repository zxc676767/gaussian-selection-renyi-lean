import Run18PeakMoveBase

/-! Feasibility and leader comparison under a one-follower variation. -/
noncomputable section
open Real Set Filter
open scoped Topology
namespace Selection

variable {ι : Type*} {F : Filter ι} {b : ι → ℝ} {u h x t y m s : ℝ}

variable {n : ℕ} {p : Fin (n+1) → ℝ} {j : Fin (n+1)}

variable {r g f : ι → ℝ} {N : ι → ℕ}

variable {a ε : ℝ} {l : ℕ}

variable {i : Fin (n+1)} {P : ι → Fin (n+1) → ℝ} {I J : ι → Fin (n+1)}

theorem peakmove18_law (hne : j ≠ i) (hp : Law p) (hy : 0 ≤ y)
    (hh : centerlaw18R u * y ≤ p i + p j) :
    Law (peakmove18P p i j u y) := by
  constructor
  · intro k
    rw [peakmove18P]
    split
    · exact sub_nonneg.mpr hh
    split
    · exact mul_nonneg (centerlaw18_radius _).le hy
    exact hp.1 k
  have h := peakmove18_sum hne p u (p j / centerlaw18R u) id
  rw [peakmove18_eq] at h
  change (∑ k, id (peakmove18P p i j u y k)) = 1
  rw [peakmove18_sum hne]
  simp only [id] at h ⊢
  linarith only [h,hp.2]

theorem peakmove18_leader (hne : j ≠ i) (hp : Law p) (hy : 0 ≤ y)
    (hh : 1/2 ≤ p i + p j - centerlaw18R u * y) :
    Law (peakmove18P p i j u y) ∧
      ∀ k, peakmove18P p i j u y k ≤ peakmove18P p i j u y i := by
  have hw := peakmove18_law hne hp hy (show centerlaw18R u * y ≤ p i+p j by linarith)
  refine ⟨hw,?_⟩
  intro k
  by_cases hk : k = i
  · rw [hk]
  have h1 : peakmove18P p i j u y k + peakmove18P p i j u y i ≤ 1 := by
    rw [← hw.2,← Finset.add_sum_erase _ _ (Finset.mem_univ k)]
    refine add_le_add le_rfl ?_
    exact Finset.single_le_sum (f:=peakmove18P p i j u y) (fun t _ => hw.1 t)
      (Finset.mem_erase.mpr ⟨Ne.symm hk,Finset.mem_univ _⟩)
  have h2 : 1/2 ≤ peakmove18P p i j u y i := by simpa only [peakmove18P,if_pos rfl] using hh
  linarith only [h1,h2]

end Selection
