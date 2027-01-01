import Upper17Model

noncomputable section
open Real Set Filter
open scoped Topology
namespace Selection

variable {n k l m : ℕ} [NeZero n] {α h u d : ℝ}
open MeasureTheory ProbabilityTheory

theorem upper17_mass (hk : 0 < k) (l m : ℕ) (u d w : ℝ) :
    0 < orbit11J k l m u d w := by
  let B := Orbit11Block.canon (le_refl (k+l+m))
  obtain ⟨hp,he⟩ := B.seed_ok hk
  rw [←B.score he]
  exact gaussianJ_pos hp _ _

namespace Orbit11Block
variable (B : Orbit11Block n k l m)

omit [NeZero n] in
theorem upper17_support (hk : 0 < k) (u d : ℝ) :
    positiveSupport (B.ray u d) = B.support :=
  B.supported (upper17_mass hk _ _ _ _ _) (upper17_mass hk _ _ _ _ _)
    (upper17_mass hk _ _ _ _ _)

theorem upper17_realized (hk : 0 < k) (u d : ℝ) :
    pickMass (gaussianSpace n) (rule (B.ray u d) (fun i x => x i) (B.offsets u d))
      = B.ray u d := by
  obtain ⟨r,hr⟩ := active_exists (B.ray_law hk u d)
  have he := B.upper17_support hk u d
  ext i
  by_cases hi : i ∈ B.support
  · have hi' : 0 < B.ray u d i := mem_positiveSupport.mp (he.symm ▸ hi)
    exact (pickMass_gaussianJ hi' _).trans (B.ray_score he u d hi)
  have hz : gaussianSpace n
      {x | rule (B.ray u d) (fun j y => y j) (B.offsets u d) x = i} = 0 := by
    apply measure_mono_null _ (ae_iff.mp (rule_wins (canonical_scores n).2.2 hr (B.offsets u d)))
    intro x hx hw
    have h : rule (B.ray u d) (fun j y => y j) (B.offsets u d) x = i := hx
    exact hi (he ▸ mem_positiveSupport.mpr (show 0 < B.ray u d i from h ▸ hw.1))
  simp [pickMass,hz]
  rw [ray,B.vecZero hi]

theorem upper17_trial_width (hk : 0 < k) (u d : ℝ) :
    trialReward (B.ray u d) (B.offsets u d) = gaussianWidth (B.ray u d) := by
  have hp := B.ray_law hk u d
  obtain ⟨r,hr⟩ := active_exists hp
  obtain ⟨hz,_,ht⟩ := canonical_scores n
  have hm := rule_measurable (Z := fun i (x : Fin n → ℝ) => x i)
    (fun i => measurable_pi_apply i) (B.ray u d) (B.offsets u d)
  have he := (reward_eq_faceCost_iff hz ht hp hr hm (B.upper17_realized hk u d) (B.offsets u d)).mpr
    (Filter.EventuallyEq.refl _ _)
  exact le_antisymm (reward_le_width hz hm (B.upper17_realized hk u d))
    ((width_le_faceCost hz hp hr (B.offsets u d)).trans_eq he.symm)

theorem upper17_sum (hk : 0 < k) (u d : ℝ) :
    gaussianWidth (B.ray u d) =
      k * (∫ t, orbit11Weight k l m u d 0 t) +
      l * (∫ t, orbit11Weight k l m u d (-(u*d)) t) +
      m * (∫ t, orbit11Weight k l m u d (-d) t) := by
  have he := B.upper17_support hk u d
  rw [←B.upper17_trial_width hk u d,orbit11_trial_sum (B.ray_law hk u d),he]
  simp only [B.kernel he]
  exact B.sum_support 0 (-(u*d)) (-d) (fun w => ∫ t, orbit11Weight k l m u d w t)

include B in
theorem upper17_total (hk : 0 < k) (u d : ℝ) :
    k * orbit11A k l m u d + l * orbit11B k l m u d + m * orbit11C k l m u d = 1 := by
  exact (B.vector_law (upper17_mass hk _ _ _ _ _) (upper17_mass hk _ _ _ _ _)
    (upper17_mass hk _ _ _ _ _)).mp (B.ray_law hk u d)

end Orbit11Block

end Selection