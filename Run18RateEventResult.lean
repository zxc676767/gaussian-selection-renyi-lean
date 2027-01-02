import Run18RateEventLimit

/-! Uniform relative displacement and strict direction at all true transitions, simultaneously for every adjacent pair of support sizes at fixed dimension. -/
noncomputable section
open Real Set Filter
open scoped Topology
namespace Selection

variable {ι : Type*} {F : Filter ι} {b : ι → ℝ} {u h x t y m s : ℝ}

variable {n : ℕ} {p : Fin (n+1) → ℝ} {j : Fin (n+1)}

variable {r g f : ι → ℝ} {N : ι → ℕ}

variable {a ε : ℝ} {l : ℕ}

theorem rateevent18_relative (n : ℕ) [NeZero n] (i : Fin (n-1)) :
    Tendsto (fun u => (centerlaw18M u (rateevent18H n u i) - rung18Next (i.val+1)) /
      (ratescale18R u * rung18Next (i.val+1))) (𝓝[>] 0) (𝓝 ratedil18K) := by
  have hp : 0 < rung18Next (i.val+1) := rung18_positive (Nat.succ_pos _) (Nat.succ_pos _)
  have ht := (rateevent18_limit n i).div_const (rung18Next (i.val+1))
  rw [mul_div_cancel_right₀ _ hp.ne'] at ht
  simpa only [div_div] using ht

theorem rateevent18_result (n : ℕ) [NeZero n] (he : 0 < ε) :
    ∀ᶠ u : ℝ in 𝓝[>] 0, ∀ i : Fin (n-1), ∃! h : ℝ,
      h ∈ Ioo 0 (log ↑(n+1 : ℕ)) ∧ trsupp18Sizes n u h = {i.val+2,i.val+3} ∧
      rung18Next (i.val+1) < centerlaw18M u h ∧
      |(centerlaw18M u h - rung18Next (i.val+1)) /
        (ratescale18R u * rung18Next (i.val+1)) - ratedil18K| < ε := by
  have hb : Tendsto (fun u : ℝ => u) (𝓝[>] 0) (𝓝[>] 0) := tendsto_id
  apply eventually_all.mpr
  intro i
  have hp : 0 < rung18Next (i.val+1) := rung18_positive (Nat.succ_pos _) (Nat.succ_pos _)
  have ht := rateevent18_relative n i
  filter_upwards [rateevent18_table n,rateevent18_identify n,ratescale18_pos hb,
    ht.eventually (lt_mem_nhds ratedil18_positive),ht.eventually (Metric.ball_mem_nhds _ he)]
    with u hu hid hr hq ha
  have hh := ordcount18_inside hu i
  refine ⟨rateevent18H n u i,⟨hh,ordcount18_rank hu.1 i (hu.2.2 _ hh),?_,?_⟩,?_⟩
  · exact sub_pos.mp ((div_pos_iff_of_pos_right (mul_pos hr hp)).mp hq)
  · rw [Real.dist_eq] at ha
    exact ha
  rintro h ⟨hh',hs,_⟩
  apply (hid i h).mp
  rw [hs]
  exact ⟨hh',Or.inl rfl,Or.inr rfl⟩

end Selection
