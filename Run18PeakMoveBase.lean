import Run18TraceLawConcave
import Run18TailWidthBase

/-! Change one rescaled follower and compensate at the leader, keeping every other label fixed. -/
noncomputable section
open Real Set Filter
open scoped Topology
namespace Selection

variable {ι : Type*} {F : Filter ι} {b : ι → ℝ} {u h x t y m s : ℝ}

variable {n : ℕ} {p : Fin (n+1) → ℝ} {j : Fin (n+1)}

variable {r g f : ι → ℝ} {N : ι → ℕ}

variable {a ε : ℝ} {l : ℕ}

variable {i : Fin (n+1)} {P : ι → Fin (n+1) → ℝ} {I J : ι → Fin (n+1)}

def peakmove18P (p : Fin (n+1) → ℝ) (i j : Fin (n+1)) (u y : ℝ) (k : Fin (n+1)) :=
  if k = i then p i + p j - centerlaw18R u * y
  else if k = j then centerlaw18R u * y else p k

def peakmove18Other (p : Fin (n+1) → ℝ) (i j : Fin (n+1)) (φ : ℝ → ℝ) :=
  ∑ k ∈ (Finset.univ.erase i).erase j, φ (p k)

theorem peakmove18_eq (i j : Fin (n+1)) (p : Fin (n+1) → ℝ) (u : ℝ) :
    peakmove18P p i j u (p j / centerlaw18R u) = p := by
  ext k
  rw [peakmove18P,mul_div_cancel₀ _ (centerlaw18_radius _).ne']
  split
  · subst k
    rw [add_sub_cancel_right]
  split
  · subst k
    rfl
  rfl

theorem peakmove18_erase (hne : j ≠ i) (p : Fin (n+1) → ℝ) (u y : ℝ) (φ : ℝ → ℝ) :
    (∑ k ∈ Finset.univ.erase i, φ (peakmove18P p i j u y k)) =
      φ (centerlaw18R u * y) + peakmove18Other p i j φ := by
  have hj : j ∈ Finset.univ.erase i := Finset.mem_erase.mpr ⟨hne,Finset.mem_univ _⟩
  rw [← Finset.add_sum_erase _ _ hj,peakmove18P,if_neg hne,if_pos rfl]
  congr 1
  apply Finset.sum_congr rfl
  intro k hk
  obtain ⟨hk',hh⟩ := Finset.mem_erase.mp hk
  rw [peakmove18P,if_neg (Finset.mem_erase.mp hh).1,if_neg hk']

theorem peakmove18_sum (hne : j ≠ i) (p : Fin (n+1) → ℝ) (u y : ℝ) (φ : ℝ → ℝ) :
    (∑ k, φ (peakmove18P p i j u y k)) =
      φ (p i + p j - centerlaw18R u * y) +
        (φ (centerlaw18R u * y) + peakmove18Other p i j φ) := by
  rw [← Finset.add_sum_erase _ _ (Finset.mem_univ i),peakmove18_erase hne,
    peakmove18P,if_pos rfl]

end Selection
