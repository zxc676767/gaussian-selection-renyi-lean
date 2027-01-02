import Run18TailMassDelete

/-! Compactness of rescaled tails and exact mass of their cluster points. -/
noncomputable section
open Real Set Filter
open scoped Topology
namespace Selection

variable {n : ℕ} {p : Fin n → ℝ} {j : Fin n} {x u h r m : ℝ}

variable {ι : Type*} {F : Filter ι} {b f : ι → ℝ} {N : ι → ℕ}

theorem tailmass18_cluster [F.NeBot] {Y : ι → Fin n → ℝ}
    (hy : ∀ᶠ i in F, ∀ k, 0 ≤ Y i k)
    (hs : Tendsto (fun i => ∑ k, Y i k) F (𝓝 m)) (ht : Tendsto Y F (𝓝 p)) :
    p ∈ shiftpair18Set n m := by
  have hc : Continuous (fun x : Fin n → ℝ => ∑ i, x i) :=
    continuous_finset_sum _ (fun i _ => continuous_apply i)
  refine ⟨fun k => ?_,tendsto_nhds_unique ((hc.tendsto _).comp ht) hs⟩
  exact ge_of_tendsto (((continuous_apply k).tendsto p).comp ht) (hy.mono fun _ h => h k)

theorem tailmass18_subseq {Y : ℕ → Fin n → ℝ}
    (hy : ∀ᶠ i in atTop, ∀ k, 0 ≤ Y i k)
    (hs : Tendsto (fun i => ∑ k, Y i k) atTop (𝓝 m)) :
    ∃ p ∈ shiftpair18Set n m, ∃ φ : ℕ → ℕ, StrictMono φ ∧ Tendsto (Y ∘ φ) atTop (𝓝 p) := by
  have hh : ∀ᶠ i in atTop, Y i ∈ Icc (0 : Fin n → ℝ) (fun _ => m+1) := by
    filter_upwards [hy,hs.eventually (gt_mem_nhds (lt_add_of_pos_right m zero_lt_one))]
      with i hi hl
    refine ⟨hi,fun k => ?_⟩
    exact le_trans (Finset.single_le_sum (f := Y i) (fun j _ => hi j) (Finset.mem_univ k))
      (le_of_lt hl)
  obtain ⟨q,_,φ,hφ,ht⟩ := isCompact_Icc.tendsto_subseq' hh.frequently
  refine ⟨q,?_,φ,hφ,ht⟩
  exact tailmass18_cluster (Y := Y ∘ φ) (hφ.tendsto_atTop.eventually hy)
    (hs.comp hφ.tendsto_atTop) ht

end Selection
