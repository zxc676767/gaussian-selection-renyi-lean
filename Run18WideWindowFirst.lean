import Run18RateWindowResult

/-! The strict count stays below the last row up to and including its threshold. -/
noncomputable section
open Real Set Filter
open scoped Topology
namespace Selection

variable {ι : Type*} {F : Filter ι} {b : ι → ℝ} {u h x t y m s : ℝ}

variable {n : ℕ} {p : Fin (n+1) → ℝ} {j : Fin (n+1)}

variable {r g f : ι → ℝ} {N : ι → ℕ}

variable {a ε : ℝ} {l : ℕ}

theorem widewindow18_first (r : ℕ) (hle : h ≤ rateuniversal18H r u) :
    ∃ k ∈ ratewindow18Set (r+2) u h, k ≤ r+2 := by
  let S := Finset.univ.filter (fun i => ratewindow18H (r+2) u i < h)
  have hs : S ⊂ Finset.univ := by
    refine ⟨Finset.subset_univ _,fun he => ?_⟩
    have hi := he (Finset.mem_univ (rateuniversal18Index r))
    exact not_lt_of_ge hle (Finset.mem_filter.mp hi).2
  have hc := Finset.card_lt_card hs
  rw [Finset.card_univ,Fintype.card_fin] at hc
  exact ⟨2+S.card,Or.inl rfl,by omega⟩

end Selection
