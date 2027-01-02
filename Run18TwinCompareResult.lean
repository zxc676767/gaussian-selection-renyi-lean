import Run18TwinCompareRange

/-! Compactness applies to the signed variable even across the merger of the two costs. -/
noncomputable section
open Real Set Filter
open scoped Topology
namespace Selection

variable {n k l m : ℕ} {α h u d : ℝ}

variable {x y a b : ℝ} {f g : ℝ → ℝ} {i j r : ℕ}

def twincompare18D (m j : ℕ) (α d : ℝ) :=
  twinray18W 1 m d - twincompare18Q j α (twinlevel18H 1 m α d)

theorem twincompare18_analytic (ha : 1 < α) (hm : 0 < m) (hj : m < j) :
    AnalyticOnNhd ℝ (twincompare18D m j α) univ := by
  intro r _
  exact (twinray18_result zero_lt_one hm r).sub
    ((twincompare18_regular ha (hm.trans hj) (twincompare18_range ha hm hj r)).comp
      (twininverse18_entropy zero_lt_one hm ha r))

theorem twincompare18_finite (hf : AnalyticOnNhd ℝ f univ)
    (hn : ∃ r, f r ≠ 0) (a b : ℝ) : {r ∈ Icc a b | f r = 0}.Finite := by
  by_contra hi
  have hs : {r ∈ Icc a b | f r = 0} ⊆ Icc a b := fun _ ht => ht.1
  obtain ⟨x,_,hp⟩ := Set.Infinite.exists_accPt_of_subset_isCompact hi isCompact_Icc hs
  have he : ∃ᶠ t in 𝓝[≠] x, t ∈ {r ∈ Icc a b | f r = 0} := frequently_mem_iff_neBot.mpr hp
  have hz := hf.eqOn_zero_of_preconnected_of_frequently_eq_zero isPreconnected_univ (mem_univ x)
    (he.mono fun _ ht => ht.2)
  obtain ⟨t,ht⟩ := hn
  exact ht (hz (mem_univ t))

theorem twincompare18_result (ha : 1 < α) (hm : 0 < m) (hj : m < j)
    (hn : ∃ r, twincompare18D m j α r ≠ 0) (a b : ℝ) :
    {r ∈ Icc a b | twincompare18D m j α r = 0}.Finite :=
  twincompare18_finite (twincompare18_analytic ha hm hj) hn a b

end Selection
