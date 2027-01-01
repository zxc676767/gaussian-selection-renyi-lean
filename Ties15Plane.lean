import Mathlib.Analysis.Complex.AbsMax
import Mathlib.Analysis.Complex.RemovableSingularity
import Mathlib.Tactic

noncomputable section
open Set Filter Metric Complex
open scoped Topology
namespace Selection

abbrev Space15 := ℂ × ℂ
def line15 (p v : Space15) (z : ℂ) : Space15 := p + z • v

theorem line15_cont (v : Space15) :
    Continuous (fun w : Space15 × ℂ => line15 w.1 v w.2) :=
  continuous_fst.add (continuous_snd.smul continuous_const)

theorem line15_zero (p v : Space15) : line15 p v 0 = p := by simp [line15]

theorem line15_slide (p v : Space15) (z w : ℂ) :
    line15 (line15 p v z) v w = line15 p v (z+w) := by
  simp only [line15,add_smul,add_assoc]

theorem line15_pre {U : Set Space15} (ho : IsOpen U) (p v : Space15) :
    IsOpen (line15 p v ⁻¹' U) :=
  ho.preimage (continuous_const.add (continuous_id.smul continuous_const))

theorem line15_uniform {R : Set (Space15 × ℂ)} {K : Set ℂ} {p : Space15}
    (hk : IsCompact K) (hr : ∀ z ∈ K, R ∈ 𝓝 (p,z)) :
    ∀ᶠ q in 𝓝 p, ∀ z ∈ K, (q,z) ∈ R := by
  have h : ({p} : Set Space15) ×ˢ K ⊆ interior R := by
    rintro ⟨q,z⟩ ⟨rfl : q = p,hz⟩
    exact mem_interior_iff_mem_nhds.mpr (hr z hz)
  obtain ⟨A,B,hA,_,ha,hb,hh⟩ :=
    generalized_tube_lemma isCompact_singleton hk isOpen_interior h
  filter_upwards [hA.mem_nhds (ha (mem_singleton p))] with q hq
  exact fun z hz => interior_subset (hh (show (q,z) ∈ A ×ˢ B from ⟨hq,hb hz⟩))

/- A maximum-principle form of division with a parameter. Continuity is
only assumed away from the zero plane. No derivative in the transverse
parameter is needed. -/
set_option maxHeartbeats 700000 in
theorem line15_restore {U : Set Space15} {p v : Space15} {g : Space15 → ℂ}
    (ho : IsOpen U) (hp : p ∈ U)
    (hd : ∀ q, DifferentiableOn ℂ (fun z => g (line15 q v z)) (line15 q v ⁻¹' U))
    (hc : ∀ z : ℂ, z ≠ 0 → line15 p v z ∈ U → ContinuousAt g (line15 p v z)) :
    ContinuousAt g p := by
  obtain ⟨r,hr,hb⟩ := Metric.nhds_basis_closedBall.mem_iff.mp
    ((line15_pre ho p v).mem_nhds (show (0:ℂ) ∈ line15 p v ⁻¹' U by
      simpa [line15_zero]))
  have hdisk : ∀ᶠ q in 𝓝 p, ∀ z ∈ closedBall (0:ℂ) r, line15 q v z ∈ U := by
    apply line15_uniform (R := (fun w => line15 w.1 v w.2) ⁻¹' U) (isCompact_closedBall _ _)
    exact fun _ hz => (ho.preimage (line15_cont v)).mem_nhds (hb hz)
  apply Metric.continuousAt_iff.mpr
  intro ε hε
  have hs : ∀ᶠ q in 𝓝 p, ∀ z ∈ sphere (0:ℂ) r,
      ‖g (line15 q v z)-g (line15 p v z)‖ < ε/2 := by
    apply line15_uniform (R := {w | ‖g (line15 w.1 v w.2)-g (line15 p v w.2)‖ < ε/2})
      (isCompact_sphere _ _)
    intro z hz
    have h := hc z (ne_of_mem_sphere hz hr.ne') (hb (sphere_subset_closedBall hz))
    have h' : Continuous (fun w : Space15 × ℂ => line15 p v w.2) :=
      continuous_const.add (continuous_snd.smul continuous_const)
    have hg := ((h.comp (x := (p,z)) (line15_cont v).continuousAt).sub
      (h.comp (x := (p,z)) h'.continuousAt)).norm
    exact hg (gt_mem_nhds (by simpa [Function.comp_def] using half_pos hε))
  obtain ⟨δ,hδ,hsub⟩ := Metric.mem_nhds_iff.mp (hdisk.and hs)
  refine ⟨δ,hδ,fun {q} hq => ?_⟩
  obtain ⟨hq',hq''⟩ := hsub hq
  have hm := Complex.norm_le_of_forall_mem_frontier_norm_le
    (isBounded_ball (x := (0:ℂ)) (r := r))
    (((hd q).mono (show closure (ball (0:ℂ) r) ⊆ line15 q v ⁻¹' U from
      fun z hz => hq' z (closure_ball_subset_closedBall hz))).sub
      ((hd p).mono (closure_ball_subset_closedBall.trans hb))).diffContOnCl
    (C := ε/2) (fun z hz => (hq'' z (frontier_ball_subset_sphere hz)).le)
    (subset_closure (mem_ball_self hr))
  simpa [line15_zero,dist_eq_norm] using hm.trans_lt (half_lt_self hε)

end Selection
