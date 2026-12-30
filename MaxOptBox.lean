import NearExtremaShape

/-! Stability of optimal prices up to translation on the open simplex. -/
noncomputable section
open Real Filter Set MeasureTheory
open scoped Topology
namespace Selection
variable {n : ℕ} [NeZero n] {p c : Fin n → ℝ} {α h : ℝ}

def maxOpt (z : (Fin n → ℝ) × (Fin n → ℝ)) : Prop :=
  ∀ d, gaussianFaceCost id z.1 z.2 ≤ gaussianFaceCost id z.1 d

theorem maxOpt_closed (n : ℕ) [NeZero n] :
    IsClosed {z : (Fin n → ℝ) × (Fin n → ℝ) | maxOpt z} := by
  unfold maxOpt
  rw [setOf_forall]
  apply isClosed_iInter
  intro d
  apply isClosed_le
  · exact ((faceB_continuous (canonical_scores n).1 id).comp continuous_snd).sub
      (continuous_finset_sum _ fun i _ =>
        ((continuous_apply i).comp continuous_fst).mul ((continuous_apply i).comp continuous_snd))
  exact continuous_const.sub (continuous_finset_sum _ fun i _ =>
    ((continuous_apply i).comp continuous_fst).mul continuous_const)

theorem maxOpt_box (hp : ∀ i, 0 < p i) :
    ∃ S : Set (Fin n → ℝ), IsCompact S ∧
      ∀ᶠ u in 𝓝 p, Law u → ∃ d ∈ S, maxOpt (u,d) := by
  let s := fun i => -gaussianFaceCost id p 0 / p i - 1
  refine ⟨Icc s 0, isCompact_Icc, ?_⟩
  have he : ∀ᶠ u in 𝓝 p, ∀ i, 0 < u i ∧ s i < -gaussianFaceCost id p 0 / u i := by
    apply eventually_all.mpr
    intro i
    exact ((continuous_apply i).continuousAt.eventually (Ioi_mem_nhds (hp i))).and
      ((continuousAt_const.div (continuous_apply i).continuousAt (hp i).ne').eventually
        (Ioi_mem_nhds (show s i < -gaussianFaceCost id p 0 / p i by unfold s; linarith)))
  filter_upwards [he] with u hu h
  have hr : Active u id := ⟨fun i => (hu i).1,fun _ _ => rfl⟩
  obtain ⟨hz,hm,_⟩ := canonical_scores n
  obtain ⟨v,hv⟩ := face_minimum hz hm h hr
  obtain ⟨d,hd,hd'⟩ := compact_reduction hz hm h hr _ (hv 0)
  have eq : gaussianFaceCost id u 0 = gaussianFaceCost id p 0 := by
    simp [gaussianFaceCost,cost]
  refine ⟨d,⟨fun i => ?_,hd.2⟩,fun w => hd'.trans_le (hv w)⟩
  have hle : -gaussianFaceCost id u 0 / u i ≤ d i := hd.1 i
  rw [eq] at hle
  exact (hu i).2.le.trans hle

end Selection
