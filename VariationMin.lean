import Mathlib.Analysis.Calculus.MeanValue
import Mathlib.Analysis.Calculus.LocalExtr.Basic
import Mathlib.Analysis.SpecialFunctions.Pow.Deriv
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith

/-! A second-variation test requiring no continuity of the second derivative. -/
noncomputable section
open Real Filter Set
open scoped Topology
namespace Selection

theorem variation_nonneg {F D : ℝ → ℝ} {a : ℝ}
    (hm : IsLocalMin F 0)
    (hf : ∀ᶠ t in 𝓝 (0:ℝ), HasDerivAt F (D t) t)
    (hd : HasDerivAt D a 0) : 0 ≤ a := by
  have hz : D 0 = 0 := hm.hasDerivAt_eq_zero hf.self_of_nhds
  by_contra! ha
  have hneg : ∀ᶠ t in 𝓝[>] (0:ℝ), D t < 0 := by
    filter_upwards [hd.tendsto_slope_zero_right.eventually (gt_mem_nhds ha),
      self_mem_nhdsWithin] with t ht ht'
    have ht0 : 0 < t := ht'
    simp only [zero_add, hz, sub_zero, smul_eq_mul, mem_Iio] at ht
    exact neg_of_mul_neg_right ht (inv_nonneg.mpr ht0.le)
  have h1 : ∀ᶠ t in 𝓝 (0:ℝ), F 0 ≤ F t := hm
  obtain ⟨δ,hδ,hb⟩ := Metric.mem_nhds_iff.mp ((hf.and h1).and
    (eventually_nhdsWithin_iff.mp hneg))
  have hw (t : ℝ) (ht : t ∈ Icc 0 (δ/2)) : t ∈ Metric.ball 0 δ := by
    rw [Metric.mem_ball,Real.dist_eq, sub_zero, abs_of_nonneg ht.1]
    linarith [ht.2]
  have hp := half_pos hδ
  have hh (t : ℝ) (ht : t ∈ Icc 0 (δ/2)) : HasDerivAt F (D t) t :=
    (hb (hw t ht)).1.1
  obtain ⟨t,ht,he⟩ := exists_hasDerivAt_eq_slope F D hp
    (fun t ht => (hh t ht).continuousAt.continuousWithinAt)
    (fun t ht => hh t (Ioo_subset_Icc_self ht))
  have hn : D t < 0 := (hb (hw t (Ioo_subset_Icc_self ht))).2 ht.1
  have hl : F 0 ≤ F (δ/2) := (hb (hw _ ⟨hp.le,le_rfl⟩)).1.2
  rw [he] at hn
  exact (not_lt_of_ge (div_nonneg (sub_nonneg.mpr hl) (sub_nonneg.mpr hp.le))) hn

end Selection
