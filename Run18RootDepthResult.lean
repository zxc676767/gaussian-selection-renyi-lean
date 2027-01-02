import Run18RootDepthFirst

/-! Completeness holds at every depth starting from the first equality of consecutive counts, and fails at every smaller depth. -/
noncomputable section
open Real Set Filter
open scoped Topology
namespace Selection

variable {n k l m : ℕ} {α h u d : ℝ}

variable {F : ℝ → ℝ} {a b x : ℝ} {j : ℕ}

theorem rootdepth18_result (hc : ContinuousOn F (Ioo 0 1)) (ha : 0 ≤ a) (hb : b ≤ 1)
    (hf : (rootdepth18Set F a b).Finite) (j : ℕ) :
    rootdepth18First F a b ≤ j ↔
      ∀ x, x ∈ orbit11Hits F j a b ↔ x ∈ Ioo a b ∧ F x = 0 := by
  have hmin := (rootdepth18_first hc ha hb hf).1
  refine ⟨fun hj x => ⟨orbit11_hits_sound hc ha hb,?_⟩,
    fun he => hmin.2 ((rootstop18_result hc ha hb).mpr he)⟩
  have hm : Monotone (fun i => orbit11Hits F i a b) :=
    monotone_nat_of_le_succ (fun i => rootstop18_nested F i a b)
  have ht := (rootstop18_result (j := rootdepth18First F a b) hc ha hb).mp hmin.1
  exact fun hx => hm hj ((ht x).mpr hx)

theorem rootdepth18_count (hc : ContinuousOn F (Ioo 0 1)) (ha : 0 ≤ a) (hb : b ≤ 1)
    (hf : (rootdepth18Set F a b).Finite) (hj : rootdepth18First F a b ≤ j) :
    (orbit11Hits F j a b).card = (rootdepth18Set F a b).ncard := by
  rw [Set.ncard_eq_toFinset_card _ hf]
  apply congrArg Finset.card
  ext y
  rw [hf.mem_toFinset]
  exact (rootdepth18_result hc ha hb hf j).mp hj y

end Selection
