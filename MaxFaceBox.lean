import NearExtremaShape
import VariationFace

/-! Optimal face prices. For a fixed support, compact representatives
exist in one common box for all nearby laws on the same face. -/
noncomputable section
open Real Filter Set MeasureTheory
open scoped Topology
namespace Selection

variable {n : ℕ} [NeZero n] {p c d : Fin n → ℝ} {r : Fin n → Fin n}

def maxFaceOpt (r : Fin n → Fin n) (z : (Fin n → ℝ) × (Fin n → ℝ)) : Prop :=
  ∀ d, gaussianFaceCost r z.1 z.2 ≤ gaussianFaceCost r z.1 d

theorem maxFaceOpt_closed (r : Fin n → Fin n) :
    IsClosed {z : (Fin n → ℝ) × (Fin n → ℝ) | maxFaceOpt r z} := by
  unfold maxFaceOpt
  rw [setOf_forall]
  apply isClosed_iInter
  intro d
  apply isClosed_le
  · exact ((faceB_continuous (canonical_scores n).1 r).comp continuous_snd).sub
      (continuous_finset_sum _ fun i _ =>
        ((continuous_apply i).comp continuous_fst).mul ((continuous_apply i).comp continuous_snd))
  exact continuous_const.sub (continuous_finset_sum _ fun i _ =>
    ((continuous_apply i).comp continuous_fst).mul continuous_const)

theorem maxFaceOpt.attain (hl : Law p) (hr : Active p r) (hv : maxFaceOpt r (p,c)) :
    gaussianWidth p = gaussianFaceCost r p c := by
  unfold gaussianWidth
  rw [width_eq_faceInf (canonical_scores n).1 hl hr]
  exact IsLeast.csInf_eq ⟨mem_range_self c,by rintro _ ⟨y,rfl⟩; exact hv y⟩

theorem gaussian_face_shift_active (hl : Law p) (hr : Active p r) {a : ℝ}
    (hd : ∀ i, 0 < p i → d i = c i - a) :
    gaussianFaceCost r p d = gaussianFaceCost r p c := by
  have he := faceB_translate (canonical_scores n).1 (r := r) (a := a)
    (d := d) (c := c) (fun i => hd _ (hr.1 i))
  unfold gaussianFaceCost
  rw [cost_sum _ _ _ hl,cost_sum _ _ _ hl,he]
  refine Finset.sum_congr rfl ?_
  intro i _
  rcases (hl.1 i).eq_or_lt with hi|hi
  · simp [← hi]
  rw [hd i hi]
  ring

theorem maxFaceOpt_box (hr : Active p r) :
    ∃ S : Set (Fin n → ℝ), IsCompact S ∧
      ∀ᶠ u in 𝓝 p, Law u → positiveSupport u = positiveSupport p →
        ∃ d ∈ S, maxFaceOpt r (u,d) := by
  let s := fun i => if 0 < p i then -gaussianFaceCost r p 0 / p i - 1 else 0
  refine ⟨Icc s 0,isCompact_Icc,?_⟩
  have he : ∀ᶠ u in 𝓝 p, ∀ i, 0 < p i → s i < -gaussianFaceCost r p 0 / u i := by
    apply eventually_all.mpr
    intro i
    by_cases hi : 0 < p i
    · have hl : s i < -gaussianFaceCost r p 0 / p i := by
        simp only [s,if_pos hi]
        linarith
      have ht : ContinuousAt (fun u : Fin n → ℝ => -gaussianFaceCost r p 0 / u i) p :=
        continuousAt_const.div (continuous_apply i).continuousAt hi.ne'
      filter_upwards [ht.eventually (Ioi_mem_nhds hl)] with u hu _ using hu
    exact Eventually.of_forall fun _ hi' => (hi hi').elim
  filter_upwards [he] with u hu hl hsup
  have hr' := variation_active hr hsup
  obtain ⟨hz,hm,_⟩ := canonical_scores n
  obtain ⟨v,hv⟩ := face_minimum hz hm hl hr'
  obtain ⟨d,hd,hd'⟩ := compact_reduction hz hm hl hr' _ (hv 0)
  have eq : gaussianFaceCost r u 0 = gaussianFaceCost r p 0 := by
    simp [gaussianFaceCost,cost]
  refine ⟨d,⟨fun i => ?_,hd.2⟩,fun w => hd'.trans_le (hv w)⟩
  have hle : -gaussianFaceCost r u 0 / u i ≤ d i := hd.1 i
  rw [eq] at hle
  by_cases hi : 0 < p i
  · exact (hu i hi).le.trans hle
  have hui : u i = 0 := by
    refine le_antisymm (le_of_not_gt ?_) (hl.1 i)
    intro hi'
    exact hi (mem_positiveSupport.mp (hsup ▸ mem_positiveSupport.mpr hi'))
  simpa only [s,if_neg hi,hui,div_zero] using hle

end Selection
