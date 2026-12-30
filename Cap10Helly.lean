import Mathlib.Topology.Sequences
import Act9Power

/-! Pointwise Helly selection, including values at all jumps. Project a
product cluster point onto a countable determining set before taking a sequence. -/
noncomputable section
open Set Filter Topology TopologicalSpace
namespace Selection

theorem cap10_helly {p : ℕ → ℝ → ℝ} {B : ℝ}
    (hp : ∀ n, Monotone (p n)) (hb : ∀ n t, p n t ∈ Icc 0 B) :
    ∃ q : ℝ → ℝ, ∃ σ : ℕ → ℕ, StrictMono σ ∧ ∀ t, Tendsto (fun n => p (σ n) t) atTop (𝓝 (q t)) := by
  let K := {f : ℝ → ℝ | ∀ t, f t ∈ Icc 0 B}
  have hc : IsCompact K := isCompact_pi_infinite (fun _ => isCompact_Icc)
  have hle : map p atTop ≤ 𝓟 K := le_principal_iff.mpr (mem_map.mpr (Eventually.of_forall hb))
  obtain ⟨q,_,hq⟩ := hc hle
  have hq' : MapClusterPt q atTop p := hq
  have hm : Monotone q := by
    intro a b hab
    by_contra! h
    have hn : {f : ℝ → ℝ | f b < f a} ∈ 𝓝 q :=
      (isOpen_lt (continuous_apply b) (continuous_apply a)).mem_nhds h
    obtain ⟨i,hi⟩ := (mapClusterPt_iff.mp hq' _ hn).exists
    exact (not_lt_of_ge (hp i hab)) hi
  let S := {t | ¬ ContinuousAt q t} ∪ range ((↑) : ℚ → ℝ)
  have hs : S.Countable := hm.countable_not_continuousAt.union (countable_range _)
  letI : Countable S := hs.to_subtype
  let F : (ℝ → ℝ) → S → ℝ := fun f s => f s
  have hf : Continuous F := continuous_pi fun s => continuous_apply s.val
  obtain ⟨σ,hσ,ht⟩ := FirstCountableTopology.tendsto_subseq
    (hq'.continuousAt_comp hf.continuousAt)
  have ht' (s : ℝ) (hs : s ∈ S) : Tendsto (fun n => p (σ n) s) atTop (𝓝 (q s)) :=
    tendsto_pi_nhds.mp ht ⟨s,hs⟩
  refine ⟨q,σ,hσ,fun t => ?_⟩
  by_cases hc : ContinuousAt q t
  · refine tendsto_order.mpr ⟨fun a ha => ?_, fun b hb => ?_⟩
    · obtain ⟨δ,hδ,h⟩ := Metric.mem_nhds_iff.mp (hc (Ioi_mem_nhds ha))
      obtain ⟨r,hr,hr'⟩ := exists_rat_btwn (sub_lt_self t hδ)
      have hg : a < q r := h (by
        rw [Metric.mem_ball,Real.dist_eq,abs_of_neg (sub_neg.mpr hr')]
        linarith only [hr])
      filter_upwards [(ht' r (Or.inr ⟨r,rfl⟩)).eventually (Ioi_mem_nhds hg)] with n hn
      exact lt_of_lt_of_le hn (hp _ hr'.le)
    · obtain ⟨δ,hδ,h⟩ := Metric.mem_nhds_iff.mp (hc (Iio_mem_nhds hb))
      obtain ⟨r,hr,hr'⟩ := exists_rat_btwn (lt_add_of_pos_right t hδ)
      have hg : q r < b := h (by
        rw [Metric.mem_ball,Real.dist_eq,abs_of_pos (sub_pos.mpr hr)]
        linarith only [hr'])
      filter_upwards [(ht' r (Or.inr ⟨r,rfl⟩)).eventually (Iio_mem_nhds hg)] with n hn
      exact lt_of_le_of_lt (hp _ hr.le) hn
  exact ht' _ (Or.inl hc)

end Selection
