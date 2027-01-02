import Run18RateLargeTwo

/-! Choose a maximizing path and a largest label from the existence of a maximizer with two coordinates at least as large as the radius. -/
noncomputable section
open Real Set Filter
open scoped Topology
namespace Selection

variable {ι : Type*} {F : Filter ι} {b : ι → ℝ} {u h x t y m s : ℝ}

variable {n : ℕ} {p : Fin (n+1) → ℝ} {j : Fin (n+1)}

variable {r g f : ι → ℝ} {N : ι → ℕ}

variable {a ε : ℝ} {l : ℕ}

theorem ratelarge18_choose {c : ℕ} (ht : ∀ᶠ i in F, peakpair18Win c (b i) (f i)) :
    ∃ (P : ι → Fin (c+1+1) → ℝ) (J : ι → Fin (c+1+1)),
      (∀ᶠ i in F, Orbit11Opt true (1+b i) (f i) (P i) ∧ ∀ k, P i k ≤ P i (J i)) ∧
      ∀ᶠ i in F, peakpair18Two (P i) (b i) := by
  let P i := Classical.epsilon (fun p : Fin (c+1+1) → ℝ =>
    peakpair18Two p (b i) ∧ Orbit11Opt true (1+b i) (f i) p)
  have hs : ∀ᶠ i in F, peakpair18Two (P i) (b i) ∧ Orbit11Opt true (1+b i) (f i) (P i) :=
    ht.mono fun _ hi => Classical.epsilon_spec hi
  have hj (i : ι) : ∃ j, ∀ k, P i k ≤ P i j := by
    obtain ⟨j,_,h⟩ := Finset.exists_max_image Finset.univ (P i) Finset.univ_nonempty
    exact ⟨j,fun k => h k (Finset.mem_univ k)⟩
  exact ⟨P,fun i => (hj i).choose,hs.mono fun i hi => ⟨hi.2,(hj i).choose_spec⟩,
    hs.mono fun _ hi => hi.1⟩

end Selection
