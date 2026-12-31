import Triad11Bridge
import Triad11Points

noncomputable section
open Real Set Filter
open scoped Topology
namespace Selection

open ProbabilityTheory MeasureTheory

theorem triad11_global_M {n : ℕ} {u c : Fin n → ℝ} (hp : Law u)
    (ht : ∃ i, 0 < u i ∧ c i = 0) {s : ℝ} (hs : 0 ≤ s) : 0.9 < gaussianM u c s := by
  let p := nearUniform 1
  have hp' : Law p := nearUniform_law (by decide : 0 < 1)
  have h0 : slide10Ray univ 1 = fun _ => 1 := by simp [slide10Ray]
  have hc : Cap10Law 0 (slide10Ray univ 1) := by rw [h0];exact cap10_normal
  have hm := arc10_bound le_rfl le_rfl (by norm_num : (0:ℝ)<0.9)
    (show Slide10Ray univ from Or.inl rfl) MeasurableSet.univ
    (subset_univ _) zero_lt_one hc (quad10_first quad10_job000)
  have hj : gaussianJ p 0 0 = 1 := by
    unfold p gaussianJ
    simp only [nearUniform_one,sub_zero,gaussianPhi_mul_omega]
    exact integral_gaussianPDFReal_eq_one 0 one_ne_zero
  have he : osc9Density 0 (slide10Ray univ 1) = nearDensity p 0 0 := by
    funext t
    rw [h0,osc9Density,nearDensity,neg_zero,hj,div_one,sub_zero,mul_one]
    unfold p
    rw [nearUniform_one,mul_comm]
  rw [cap10M,cap10Int,he,(near_first hp' 0 0).2] at hm
  exact hm.trans_le ((near_base_favored hp ht 0).trans ((gaussianM_increasing hp c).monotone hs))

set_option maxHeartbeats 1400000 in
set_option maxRecDepth 5000 in
theorem triad11_anchor (hc : Sharp10Matched) :
    gaussianM (nearUniform 3) 0 (-1.28) < 0.9 := by
  let z := sharp10Right 88
  have hz : z ∈ Icc (1.317:ℝ) 1.318 := by
    unfold z sharp10Right
    constructor <;> norm_num
  have ha : sharp10BlockSum sharp10Inputs15 55 = sharp10Values15 := hc 14 (by decide)
  have hb : sharp10Panels (sharp10Ri 88) 55 = sharp10Values15.2.2.2 :=
    (sharp10_block_parts ha).2.2.2
  have h1 := (sharp10_integer (sharp10_Ri 88)).1
  have h2 := (sharp10_integer (sharp10_Ri 88)).2.1
  rw [(sharp10_panel_values hb).1] at h1
  rw [(sharp10_panel_values hb).2.1] at h2
  have h3 := sharp10_read (l := 13398984670532999) (u := 13398984670533000) h1 (by decide +kernel)
  have h4 := sharp10_read (l := 11685407487494642) (u := 11685407487494643) h2 (by decide +kernel)
  push_cast at h3 h4
  have h5 := sharp10_quad (y := z) (abs_le.mpr ⟨by linarith only [hz.1],by linarith only [hz.2]⟩)
  let M := gaussianM (nearUniform 3) 0
  have hu : M (-z) ≤ 0.873 := by
    unfold M gaussianM
    rw [neg_neg]
    change sharp10B z / sharp9P z ≤ _
    rw [div_le_iff₀ (sharp10P_pos z)]
    unfold z at *
    linarith only [h3.1,h4.2,(abs_le.mp h5.1).2,(abs_le.mp h5.2.1).1]
  have hp := nearUniform_law (by decide : 0 < 3)
  have hS : positiveSupport (nearUniform 3) = Finset.univ :=
    Finset.eq_univ_iff_forall.mpr (fun i => mem_positiveSupport.mpr (nearUniform_pos (by decide) i))
  have hn : (positiveSupport (nearUniform 3)).card = 3 := by rw [hS,Finset.card_univ,Fintype.card_fin]
  have hd (t) : HasDerivAt M (deriv M t) t := ((gaussianM_smooth hp 0).1 t).hasDerivAt
  have hx : -z < -1.28 := by linarith only [hz.1]
  obtain ⟨t,ht,he⟩ := exists_hasDerivAt_eq_slope M (deriv M) hx
    (fun t _ => (hd t).continuousAt.continuousWithinAt) (fun t _ => hd t)
  have hf := (gaussianM_fisher (v := 0) (x := -t) hp (by omega)
    (nearUniform_pos (by decide) 0) (show (0:ℝ) ≤ -t by linarith only [ht.2])).2
  rw [neg_neg,hn] at hf
  push_cast at hf
  change deriv M t < _ at hf
  rw [he,div_lt_iff₀ (sub_pos.mpr hx)] at hf
  change M (-1.28) < _
  linarith only [hf,hz.2,hu]

end Selection
