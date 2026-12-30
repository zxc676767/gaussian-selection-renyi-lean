import Osc9Test
import Osc9Large

/-! The sign of the offset variation for a putative bounded-score maximizer
with zero exponent variation. This is a conditional statement about measures. -/
noncomputable section
open Set MeasureTheory
namespace Selection

def osc9Variation (m q d l : ℝ) (t : ℝ) := tail9Variation m q d l (millsL t)

theorem osc9_low {μ : Measure ℝ} {S : Set ℝ} (h : Osc9Domain μ S)
    {m q : ℝ} (hm : 0 < m) (hq : m^2 ≤ 4*q) (d l x : ℝ)
    (hi : Integrable (osc9Variation m q d l) μ)
    (hiz : Integrable (fun u => osc9Variation m q d l u*osc9Z x u) μ)
    (hiw : Integrable (fun u => osc9Variation m q d l u*gaussianOmega (u-x)) μ)
    (hf : ∫ u, osc9Variation m q d l u ∂μ = 0)
    (hz : ∫ u, osc9Variation m q d l u*osc9Z x u ∂μ = 0)
    (hh : Osc9Hinges μ (osc9Variation m q d l) (osc9Z x)) :
    ∫ u, osc9Variation m q d l u*gaussianOmega (u-x) ∂μ < 0 := by
  have he : osc9Variation m q d l = osc9F (-d-m*q+l*m) (q+2*q^2/m^2-l) (m-4*q/m) :=
    funext (osc9_coordinate m q d l)
  have hc : m-4*q/m ≤ 0 := sub_nonpos.mpr ((le_div_iff₀ hm).mpr (by rwa [← sq]))
  rw [he] at hi hiz hiw hf hz hh ⊢
  exact h.test x (osc9_cont _ _ _) (osc9_shape _ _ _ hc) (osc9_limit _ _ _) hi hiz hiw hf hz hh

end Selection
