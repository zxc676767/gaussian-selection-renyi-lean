import Run18TailSpectrumClamp

/-! Necessity of the truncation test for arbitrary convergent moments. -/
noncomputable section
open Real Set Filter
open scoped Topology
namespace Selection

variable {n : ℕ} {u h w m v z : ℝ}

variable {ι : Type*} {F : Filter ι} {N : ι → ℕ} {b f : ι → ℝ}

theorem tailspectrum18_fit [F.NeBot] {Q : ∀ i, Fin (N i) → ℝ}
    (hb : Tendsto b F (𝓝[>] 0)) (hq : ∀ᶠ i in F, Law (Q i))
    (ht : Tendsto (fun i => tailmoment18K (b i) (Q i)) F (𝓝 w)) :
    TailSpectrum18Fit F N b w := by
  have hh : ∀ᶠ i in F,
      tailmoment18K (b i) (Q i) ∈ Icc (tailspectrum18A (N i) (b i)) 1 := by
    filter_upwards [hq,(tendsto_nhdsWithin_iff.mp hb).2] with i hi hu
    exact tailspectrum18_bound hi hu
  have h1 := ge_of_tendsto ht (hh.mono fun _ h => (exp_pos _).le.trans h.1)
  have h2 := le_of_tendsto ht (hh.mono fun _ h => h.2)
  have hl := (show Tendsto (fun _ => w) F (𝓝 w) from tendsto_const_nhds).max ht
  rw [max_self] at hl
  refine ⟨⟨h1,h2⟩,tendsto_of_tendsto_of_tendsto_of_le_of_le' tendsto_const_nhds hl ?_ ?_⟩
  · exact Eventually.of_forall fun _ => le_max_left _ _
  exact hh.mono fun _ h => max_le_max le_rfl h.1

end Selection
