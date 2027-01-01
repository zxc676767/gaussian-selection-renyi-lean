import Gauss15Branch
import Ties15Entries

noncomputable section
open Set Filter Complex
open scoped Topology
namespace Selection

variable {U : Set Space15} {a b : Form15}

theorem gauss15_form (a : Form15) (p w : Space15) (z : ℂ) :
    HasDerivAt (fun t => a (line15 p w t)) (a w) z := by
  simp_rw [line15_map]
  simpa only [one_mul] using ((hasDerivAt_id' z).mul_const (a w)).const_add (a p)

theorem gauss15_edge_reg (a b : Form15) (U : Set Space15) :
    Regular15 U (fun p => gauss15Edge (a p) (b p)) := by
  exact ⟨(gauss15_edge_continuous a.continuous b.continuous).continuousOn,
    fun w p z _ => (gauss15_edge_deriv (gauss15_form a p w z)
      (gauss15_form b p w z)).differentiableAt.differentiableWithinAt⟩

theorem gauss15_l_on (hs : ∀ p ∈ U, Gauss15Safe (a p) (b p)) :
    ContinuousOn (fun p => gauss15L (a p) (b p)) U := by
  rw [continuousOn_iff_continuous_restrict]
  exact gauss15_l_continuous (a.continuous.comp continuous_subtype_val)
    (b.continuous.comp continuous_subtype_val) (fun p => hs _ p.2)

theorem gauss15_line {p : Space15} (w : Space15) (ho : IsOpen U)
    (hp : p ∈ U) (hs : ∀ q ∈ U, Gauss15Safe (a q) (b q)) (t : ℝ) :
    HasDerivAt (fun z => gauss15U t (a (line15 p w z)) (b (line15 p w z)))
      (gauss15U t (a p) (b p) *
        ((a w*gauss15Edge (a p) (b p)+b w*gauss15Edge (b p) (a p)) /
          gauss15P (a p) (b p)*t)) 0 := by
  have hc : ContinuousAt (fun z => gauss15L (a (line15 p w z)) (b (line15 p w z))) 0 := by
    have h : Continuous (line15 p w) := continuous_const.add (continuous_id.smul continuous_const)
    exact ((gauss15_l_on hs).continuousAt
      (ho.mem_nhds (by rwa [line15_zero] : line15 p w 0 ∈ U))).comp h.continuousAt
  have he : ∀ᶠ z in 𝓝 (0:ℂ), exp (gauss15L (a (line15 p w z)) (b (line15 p w z))) =
      gauss15P (a (line15 p w z)) (b (line15 p w z)) := by
    filter_upwards [(line15_pre ho p w).mem_nhds
      (by simpa only [mem_preimage,line15_zero] using hp : 0 ∈ line15 p w ⁻¹' U)] with z hz
    exact gauss15_exp (hs _ hz)
  have h := gauss15_u_deriv t hc he
    (gauss15_p_deriv (gauss15_form a p w) (gauss15_form b p w) 0)
  simpa only [line15_zero,gauss15U] using h

theorem gauss15_u_reg (t : ℝ) (ho : IsOpen U)
    (hs : ∀ p ∈ U, Gauss15Safe (a p) (b p)) :
    Regular15 U (fun p => gauss15U t (a p) (b p)) :=
  ⟨((gauss15_l_on hs).mul continuousOn_const).cexp,fun w => along15_center
    fun _ hp => (gauss15_line w ho hp hs t).differentiableAt⟩

end Selection