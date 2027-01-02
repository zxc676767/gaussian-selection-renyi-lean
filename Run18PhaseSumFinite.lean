import Run18RootDepthBound
import Mathlib.Analysis.Analytic.IsolatedZeros

/-! On a compact interval, one nonzero value suffices to ensure a finite interior zero set. -/
noncomputable section
open Real Set Filter
open scoped Topology
namespace Selection

variable {n k l m : ℕ} {α h u d : ℝ}

variable {F g : ℝ → ℝ} {a b c x : ℝ}

theorem phasesum18_finite (hf : AnalyticOnNhd ℝ F (Icc a b))
    (hn : ∃ t ∈ Icc a b, F t ≠ 0) : (rootdepth18Set F a b).Finite := by
  by_contra hi
  have hs : rootdepth18Set F a b ⊆ Icc a b :=
    fun _ ht => ⟨ht.1.1.le,ht.1.2.le⟩
  obtain ⟨x,hx,hp⟩ := Set.Infinite.exists_accPt_of_subset_isCompact hi isCompact_Icc hs
  have he : ∃ᶠ t in 𝓝[≠] x, t ∈ rootdepth18Set F a b := frequently_mem_iff_neBot.mpr hp
  have hz := hf.eqOn_zero_of_preconnected_of_frequently_eq_zero isPreconnected_Icc hx
    (he.mono fun _ ht => ht.2)
  obtain ⟨t,ht,hne⟩ := hn
  exact hne (hz ht)

end Selection
