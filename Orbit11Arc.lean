import Orbit11Continuous
import Orbit11Value

noncomputable section
open Real Set Filter
open scoped Topology
namespace Selection

variable {n k l m : ℕ} [NeZero n] {α h u d : ℝ}
open MeasureTheory ProbabilityTheory

namespace Orbit11Block
variable (B : Orbit11Block n k l m)

theorem realized (H : Orbit11Shape k l m u) (d : ℝ) :
    pickMass (gaussianSpace n) (rule (B.ray u d) (fun i x => x i) (B.offsets u d))
      = B.ray u d := by
  obtain ⟨r,hr⟩ := active_exists (B.ray_law H.left u d)
  have he := B.ray_support H d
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

theorem trial_width (H : Orbit11Shape k l m u) (d : ℝ) :
    trialReward (B.ray u d) (B.offsets u d) = gaussianWidth (B.ray u d) := by
  have hp := B.ray_law H.left u d
  obtain ⟨r,hr⟩ := active_exists hp
  obtain ⟨hz,_,ht⟩ := canonical_scores n
  have hm := rule_measurable (Z := fun i (x : Fin n → ℝ) => x i)
    (fun i => measurable_pi_apply i) (B.ray u d) (B.offsets u d)
  have he := (reward_eq_faceCost_iff hz ht hp hr hm (B.realized H d) (B.offsets u d)).mpr
    (Filter.EventuallyEq.refl _ _)
  exact le_antisymm (reward_le_width hz hm (B.realized H d))
    ((width_le_faceCost hz hp hr (B.offsets u d)).trans_eq he.symm)

theorem arc_value (H : Orbit11Shape k l m u) (hd : 0 < d) :
    gaussianWidth (B.ray u d) = orbit11Value k l m u d := by
  have he := B.ray_support H d
  rw [← B.trial_width H d,orbit11_trial_sum (B.ray_law H.left u d),he,orbit11_value H hd]
  simp only [B.kernel he]
  exact B.sum_support 0 (-(u*d)) (-d) (fun w => ∫ t, orbit11Weight k l m u d w t)

end Orbit11Block

theorem orbit11_arc_feasible (H : Orbit11Shape k l m u) (ha : 1 < α)
    (lo : log k < h) (hi : h < log ((k:ℝ)+l+m)) (hn : k+l+m ≤ n) :
    let p := orbit11Law α h u hn
    Law p ∧ entropy α p = h ∧ gaussianWidth p = orbit11Width k l m α h u :=
  ⟨(Orbit11Block.canon hn).ray_law H.left _ _,
    (Orbit11Block.canon hn).ray_entropy H ha (H.scale ha lo hi),
    (Orbit11Block.canon hn).arc_value H (H.scale ha lo hi).1⟩

end Selection
