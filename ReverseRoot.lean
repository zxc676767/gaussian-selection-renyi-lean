import ScoreDerivMean
import MillsSqrt

/-! Every positive level of the reverse-hazard sum has a unique real crossing. -/
noncomputable section
open Filter
open scoped Topology
namespace Selection
variable {n : ℕ} {p : Fin n → ℝ}

theorem reverse_strict (hp : Law p) (v : Fin n → ℝ) :
    StrictAnti (gaussianReverseSum p v) := by
  intro x y h
  unfold gaussianReverseSum
  exact Finset.sum_lt_sum_of_nonempty (Finset.card_pos.mp (support_pos hp))
    fun i _ => gaussianOmega_strictAnti (sub_lt_sub_right h (v i))

theorem reverse_continuous (p v : Fin n → ℝ) :
    Continuous (gaussianReverseSum p v) := by
  have hω : Continuous gaussianOmega :=
    continuous_iff_continuousAt.mpr fun t => (gaussianOmega_deriv t).continuousAt
  unfold gaussianReverseSum
  exact continuous_finset_sum _ fun i _ => hω.comp (continuous_id.sub continuous_const)

theorem reverse_zero_limit (p v : Fin n → ℝ) :
    Tendsto (gaussianReverseSum p v) atTop (𝓝 0) := by
  have h : Tendsto (gaussianReverseSum p v) atTop (𝓝 (∑ _i ∈ positiveSupport p, (0 : ℝ))) := by
    unfold gaussianReverseSum
    refine tendsto_finset_sum _ fun i _ => ?_
    have ht : Tendsto (fun t : ℝ => t - v i) atTop atTop := by
      refine tendsto_atTop.2 fun b => ?_
      filter_upwards [eventually_ge_atTop (b + v i)] with x hx
      exact le_sub_iff_add_le.mpr hx
    exact gaussianOmega_tendsto.comp ht
  simpa using h

theorem reverse_root (hp : Law p) (v : Fin n → ℝ) (a : ℝ) (ha : 0 < a) :
    ∃ b : ℝ, gaussianReverseSum p v b = a := by
  obtain ⟨i, hi⟩ := Finset.card_pos.mp (support_pos hp)
  let x := v i - a
  have hx : a ≤ gaussianReverseSum p v x := by
    have h : a < gaussianOmega (x - v i) := by
      have hl := millsL_pos (x - v i)
      unfold millsL at hl
      dsimp [x] at hl ⊢
      linarith
    exact h.le.trans (Finset.single_le_sum
      (f := fun j => gaussianOmega (x - v j)) (fun _ _ => (gaussianOmega_pos _).le) hi)
  obtain ⟨y, hy, hxy⟩ := (((reverse_zero_limit p v).eventually (gt_mem_nhds ha)).and
    (eventually_ge_atTop x)).exists
  obtain ⟨b, _, hb⟩ := intermediate_value_Icc' hxy (reverse_continuous p v).continuousOn
    (show a ∈ _ from ⟨hy.le, hx⟩)
  exact ⟨b,hb⟩

theorem reverse_unique (hp : Law p) (v : Fin n → ℝ) (a : ℝ) (ha : 0 < a) :
    ∃! b : ℝ, gaussianReverseSum p v b = a := by
  obtain ⟨b,hb⟩ := reverse_root hp v a ha
  exact ⟨b,hb,fun c hc => (reverse_strict hp v).injective (hc.trans hb.symm)⟩

end Selection
