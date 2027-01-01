import Ties15Divide
import Mathlib.Analysis.Complex.LocallyUniformLimit

noncomputable section
open Set Filter Metric Complex
open scoped Topology
namespace Selection

variable {U : Set Space15} {p v w : Space15} {f g : Space15 → ℂ} {L : Form15}

theorem line15_disk {r : ℝ} (h : closedBall (0:ℂ) r ⊆ line15 p w ⁻¹' U)
    (ho : IsOpen U) :
    ∀ᶠ q in 𝓝 p, ball (0:ℂ) r ⊆ line15 q w ⁻¹' U := by
  have he : ∀ᶠ q in 𝓝 p, ∀ z ∈ closedBall (0:ℂ) r, line15 q w z ∈ U := by
    apply line15_uniform (R := (fun a => line15 a.1 w a.2) ⁻¹' U) (isCompact_closedBall _ _)
    exact fun _ hz => (ho.preimage (line15_cont w)).mem_nhds (h hz)
  filter_upwards [he] with q hq
  exact fun z hz => hq z (ball_subset_closedBall hz)

theorem line15_converge {r : ℝ} (h : closedBall (0:ℂ) r ⊆ line15 p w ⁻¹' U)
    (ho : IsOpen U) (hc : ContinuousOn g U) :
    TendstoUniformlyOn (fun q z => g (line15 q w z)) (fun z => g (line15 p w z))
      (𝓝 p) (ball 0 r) := by
  apply Metric.tendstoUniformlyOn_iff.mpr
  intro ε hε
  have hs : ∀ᶠ q in 𝓝 p, ∀ z ∈ closedBall (0:ℂ) r,
      dist (g (line15 p w z)) (g (line15 q w z)) < ε := by
    apply line15_uniform (R := {a | dist (g (line15 p w a.2)) (g (line15 a.1 w a.2)) < ε})
      (isCompact_closedBall _ _)
    intro z hz
    have hc' := hc.continuousAt (ho.mem_nhds (h hz))
    have h' : Continuous (fun a : Space15 × ℂ => line15 p w a.2) :=
      continuous_const.add (continuous_snd.smul continuous_const)
    have hp := (hc'.comp (x := (p,z)) h'.continuousAt).dist
      (hc'.comp (x := (p,z)) (line15_cont w).continuousAt)
    exact hp (gt_mem_nhds (by simpa [Function.comp_def] using hε))
  filter_upwards [hs] with q hq
  exact fun z hz => hq z (ball_subset_closedBall hz)

theorem div15_away (ho : IsOpen U) (hd : Along15 U w f) {z : ℂ}
    (hz : line15 p w z ∈ U) (hn : L (line15 p w z) ≠ 0) :
    DifferentiableAt ℂ (fun t => Div15 L v f (line15 p w t)) z := by
  have ha : DifferentiableAt ℂ (fun t => L (line15 p w t)) z := by
    simp_rw [line15_map]
    fun_prop
  refine (((hd p).differentiableAt ((line15_pre ho p w).mem_nhds hz)).div ha hn).congr_of_eventuallyEq ?_
  filter_upwards [ha.continuousAt.eventually_ne hn] with t ht
  exact div15_off ht

set_option maxHeartbeats 620000 in
theorem div15_parallel (ho : IsOpen U) (hp : p ∈ U) (hl : L v = 1)
    (hc : ContinuousOn (Div15 L v f) U) (hd : Along15 U w f) (hh : L p = 0)
    (hw : L w = 0) :
    DifferentiableAt ℂ (fun z => Div15 L v f (line15 p w z)) 0 := by
  obtain ⟨r,hr,hb⟩ := Metric.nhds_basis_closedBall.mem_iff.mp
    ((line15_pre ho p w).mem_nhds (show (0:ℂ) ∈ line15 p w ⁻¹' U by
      simpa [line15_zero]))
  let Q := fun z => line15 p v z
  have hq : Tendsto Q (𝓝[≠] 0) (𝓝 p) := by
    have h : Continuous Q := continuous_const.add (continuous_id.smul continuous_const)
    simpa only [Q,line15_zero] using (h.tendsto 0).mono_left
      (nhdsWithin_le_nhds (s := ({0} : Set ℂ)ᶜ))
  have hu : TendstoUniformlyOn (fun z t => Div15 L v f (line15 (Q z) w t))
      (fun t => Div15 L v f (line15 p w t)) (𝓝[≠] 0) (ball 0 r) :=
    fun s hs => hq.eventually (line15_converge hb ho hc s hs)
  have he : ∀ᶠ z in 𝓝[≠] (0:ℂ),
      DifferentiableOn ℂ (fun t => Div15 L v f (line15 (Q z) w t)) (ball 0 r) := by
    filter_upwards [hq.eventually (line15_disk hb ho),self_mem_nhdsWithin] with z hz hz'
    intro t ht
    exact (div15_away ho hd (hz ht) (by
      simpa only [line15_map,Q,hh,hl,hw,mul_zero,mul_one,add_zero,zero_add] using
        (show z ≠ 0 from hz'))).differentiableWithinAt
  exact (hu.tendstoLocallyUniformlyOn.differentiableOn he isOpen_ball).differentiableAt
    (ball_mem_nhds _ hr)

end Selection
