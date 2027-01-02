import Run18TwinSecantPair

/-! A feasible offset at one radius supports the width graph at every other radius on the same face. -/
noncomputable section
open Real Set Filter
open scoped Topology
namespace Selection

variable {n k l m : ℕ} {α h u d : ℝ}

open MeasureTheory ProbabilityTheory
variable {x y a b : ℝ}

namespace Orbit11Block
variable [NeZero n] (B : Orbit11Block n k 0 m)
include B

theorem twinsecant18_dual (hk : 0 < k) (x y : ℝ) :
    twinray18W k m y - m * orbit11C k 0 m (1/2) y * x ≤
      twinray18W k m x - m * orbit11C k 0 m (1/2) x * x := by
  have hp := B.ray_law hk (1/2) x
  obtain ⟨r,hr⟩ := active_exists hp
  have hq := B.ray_law hk (1/2) y
  have hq' := variation_active (q:=B.ray (1/2) y) hr
    ((B.upper17_support hk _ _).trans (B.upper17_support hk _ _).symm)
  obtain ⟨hz,_,ht⟩ := canonical_scores n
  have hm := rule_measurable (Z:=fun i (u : Fin n → ℝ) => u i)
    (fun i => measurable_pi_apply i) (B.ray (1/2) x) (B.offsets (1/2) x)
  have he := (reward_eq_faceCost_iff hz ht hp hr hm
    (B.upper17_realized hk (1/2) x) (B.offsets (1/2) x)).mpr (Filter.EventuallyEq.refl _ _)
  change trialReward _ _ = _ at he
  rw [B.upper17_trial_width hk,B.twinsecant18_width hk,cost,B.twinsecant18_pair] at he
  have hle := width_le_faceCost hz hq hq' (B.offsets (1/2) x)
  change gaussianWidth _ ≤ _ at hle
  rw [B.twinsecant18_width hk,cost,B.twinsecant18_pair] at hle
  linarith only [he,hle]

end Orbit11Block

end Selection
