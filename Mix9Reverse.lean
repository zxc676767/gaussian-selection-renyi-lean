import Mix9Win
noncomputable section
open Real Set MeasureTheory Filter
open scoped Topology
namespace Selection

theorem Mix9Win.reverse {μ : Measure ℝ} {x m q r : ℝ} {S : Set ℝ} {f H : ℝ → ℝ}
    (h : Mix9Win μ x S f m q r)
    (hf : ConcaveOn ℝ S f) (hm : MonotoneOn f S)
    {D : ℝ} (hd : 0 < D) (hh : ∀ z ∈ S, 0 ≤ H z)
    (hc : ConcaveOn ℝ S (fun z => f z+D*H z)) (hn : MonotoneOn (fun z => f z+D*H z) S)
    {ν : Measure ℝ} [IsProbabilityMeasure ν]
    (he : ∀ t, H (osc9Z x t) = var9Avg x ν t) :
    ∀ᶠ s in 𝓝[<] (0:ℝ), var9Moment μ (var9Avg x ν) millsL s ≤ 5 →
      var9Path μ (var9Avg x ν) 0 s ≤ osc9D m q r := by
  filter_upwards [self_mem_nhdsWithin,mem_nhdsWithin_of_mem_nhds (lt_mem_nhds (neg_neg_of_pos hd))]
    with s hs hs'
  have h0 : s < 0 := hs
  have h1 : -s ≤ D := by
    have ht : -D < s := hs'
    linarith only [ht]
  let W := fun z => 1+(-s)*H z
  have hw t : W (osc9Z x t) = var9Weight (var9Avg x ν t) s := by
    unfold W
    rw [var9Weight,if_pos h0,he]
    ring
  have hp : Pg9 (fun t => W (osc9Z x t)) := by
    simp only [W,he]
    exact (Pg9.cn _).add ((Pg9.cn _).mul (var9_avg_pg x ν))
  have hw' (z : ℝ) (hz : z ∈ S) : 0 < W z :=
    add_pos_of_pos_of_nonneg one_pos (mul_nonneg (neg_pos.mpr h0).le (hh z hz))
  obtain ⟨hc',hm'⟩ := var9_feasible (neg_pos.mpr h0).le h1 hh hf hm hc hn
  exact h.test (W := W) hp hw' hc' hm' hw

end Selection
