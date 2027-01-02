import Run18RootBoxCut

/-! Stationarity alone bounds the diameter, the number of positive coordinates and the number above the lowest level. -/
noncomputable section
open Real Set Filter
open scoped Topology
namespace Selection

variable {n k l m : ℕ} {α h u d : ℝ}

theorem PriceSolution.rootbox18_bounds [NeZero n] {p v : Fin n → ℝ} {i j t : Fin n}
    (hs : PriceSolution α h p v) (ha : 1 < α)
    (ht : 0 < p t) (htj : p t < p j) (hji : p j < p i)
    (hmin : ∀ s, 0 < p s → p t ≤ p s) :
    RankBox p v (α-1) ∧ (positiveSupport p).card ≤ rankN (rankU (α-1)) ∧
    ∀ S : Finset (Fin n), (∀ s ∈ S, p j ≤ p s) → S.card ≤ rankN (rankR (α-1)) := by
  obtain ⟨hr,hu⟩ := hs.rootbox18_cut ha ht htj hji
  have hv (s : Fin n) (hp : 0 < p s) : v t ≤ v s := hs.rank_le ha ht (hmin s hp)
  have he := rankN_size hs.law (s:=positiveSupport p) (by exact fun _ h => h)
    (fun s h => hv s (mem_positiveSupport.mp h)) hu.le
  refine ⟨hs.rank_box ?_,he,?_⟩
  · exact fun s hp => ((gaussianM_increasing hs.law v).monotone
      (neg_le_neg (hv s hp))).trans_lt hu
  intro S hS
  have hj := ht.trans htj
  exact rankN_size hs.law (s:=S) (fun s h => mem_positiveSupport.mpr (hj.trans_le (hS s h)))
    (fun s h => hs.rank_le ha hj (hS s h)) hr.le

end Selection
