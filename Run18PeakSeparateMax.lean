import Run18ScoreFlatEqual

/-! A varying runner-up converges to the maximum of any limit of the entire vector of rescaled followers. -/
noncomputable section
open Real Set Filter
open scoped Topology
namespace Selection

variable {ι : Type*} {F : Filter ι} {b : ι → ℝ} {u h x t y m s : ℝ}

variable {n : ℕ} {p : Fin (n+1) → ℝ} {j : Fin (n+1)}

variable {r g f : ι → ℝ} {N : ι → ℕ}

variable {a ε : ℝ} {l : ℕ}

variable {c : ℕ} {P : ι → Fin (c+1+1) → ℝ} {I J : ι → Fin (c+1+1)}

theorem peaksep18_max {v : Fin (c+1) → ℝ} (k : Fin (c+1)) (hk : ∀ l, v l ≤ v k)
    (hs : ∀ᶠ i in F, BandTest18Pair (P i) (1+b i) (f i) (I i) (J i))
    (hy : Tendsto (fun i => tailwidth18Y (P i) (I i) (b i)) F (𝓝 v)) :
    Tendsto (fun i => P i (J i) / centerlaw18R (b i)) F (𝓝 (v k)) := by
  apply tendsto_order.2
  have ht := tendsto_pi_nhds.mp hy
  constructor
  · intro z hz
    filter_upwards [hs,(ht k).eventually (lt_mem_nhds hz)] with i H h
    exact lt_of_lt_of_le h (div_le_div_of_nonneg_right
      (H.rest _ ((I i).succAbove_ne k)) (centerlaw18_radius _).le)
  intro z hz
  have he : ∀ᶠ i in F, ∀ l, tailwidth18Y (P i) (I i) (b i) l < z :=
    eventually_all.mpr fun l => (ht l).eventually (gt_mem_nhds ((hk l).trans_lt hz))
  filter_upwards [hs,he] with i H h
  have hne : J i ≠ I i := fun e => H.lt.ne (congrArg _ e)
  obtain ⟨l,hl⟩ := Fin.exists_succAbove_eq hne
  rw [← hl]
  exact h l

end Selection
