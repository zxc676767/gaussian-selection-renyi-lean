import Run18PhaseOrderDot

/-! Duality at the second angle bounds the change of width from below. No differentiability of prices is needed. -/
noncomputable section
open Real Set Filter
open scoped Topology
namespace Selection

variable {n k l m : ℕ} {α h u d : ℝ}

variable {x y a b c v e K L M A B C β : ℝ}
variable {F G : ℝ → ℝ} {upper : Bool}
open MeasureTheory

theorem phaseorder18_compare (S : Orbit11Shape k l m u) (T : Orbit11Shape k l m v)
    (hd : 0 < d) (he : 0 < e) :
    e * (v * l * (orbit11B k l m v e - orbit11B k l m u d) +
      m * (orbit11C k l m v e - orbit11C k l m u d)) ≤
      orbit11Value k l m v e - orbit11Value k l m u d := by
  have hk := S.left
  letI : NeZero (k+l+m) := ⟨by omega⟩
  let P := Orbit11Block.canon (le_refl (k+l+m))
  have hp := P.ray_law S.left u d
  have hq := P.ray_law T.left v e
  obtain ⟨r,hr⟩ := active_exists hq
  obtain ⟨hz,_,ht⟩ := canonical_scores (k+l+m)
  have hm := rule_measurable (Z := fun i (x : Fin (k+l+m) → ℝ) => x i)
    (fun i => measurable_pi_apply i) (P.ray v e) (P.offsets v e)
  have hv := (reward_eq_faceCost_iff hz ht hq hr hm (P.realized T e) (P.offsets v e)).mpr
    (Filter.EventuallyEq.refl _ _)
  have hs : ∀ i, 0 < P.ray u d i → 0 < P.ray v e i := by
    intro i
    rw [← mem_positiveSupport,← mem_positiveSupport,P.ray_support S,P.ray_support T]
    exact id
  have hw := width_le_containing_face hz hp hr hs (P.offsets v e)
  change trialReward (P.ray v e) (P.offsets v e) = _ at hv
  change gaussianWidth (P.ray u d) ≤ _ at hw
  rw [P.trial_width T,P.arc_value T he,cost,P.phaseorder18_dot] at hv
  rw [P.arc_value S hd,cost,P.phaseorder18_dot] at hw
  linarith only [hv,hw]

end Selection
