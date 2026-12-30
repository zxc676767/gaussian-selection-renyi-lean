import Osc9Center
noncomputable section
open Real MeasureTheory Filter Set
open scoped Topology
namespace Selection

def var9Cost (M Q R : ℝ → ℝ) (l s : ℝ) :=
  osc9D (M s) (Q s) (R s) - l * M s

set_option maxHeartbeats 1000000
theorem var9_cost_deriv {M Q R : ℝ → ℝ} {m q r k a b c : ℝ}
    (hm : 0 < m) (he : M 0 = m) (hg : Q 0 = q)
    (dM : HasDerivAt M (m*k-a) 0) (dQ : HasDerivAt Q (q*k-b) 0)
    (dR : HasDerivAt R (r*k-c) 0) (l : ℝ) :
    HasDerivAt (var9Cost M Q R l)
      (-(c + (-osc9D m q r-m*q+l*m)*k + (q+2*q^2/m^2-l)*a + (m-4*q/m)*b)) 0 := by
  have hd := ((dR.add (dM.mul dQ)).sub (((dQ.pow 2).const_mul 2).div dM
    (ne_of_eq_of_ne he hm.ne'))).sub (dM.const_mul l)
  convert hd using 1
  rw [he,hg]
  unfold osc9D
  field_simp
  ring

theorem var9_integrate {μ : Measure ℝ} {a : ℝ → ℝ} (hi : Integrable a μ)
    (hl : Integrable (fun t => millsL t*a t) μ)
    (hq : Integrable (fun t => millsQ t*a t) μ)
    (hr : Integrable (fun t => wr9R t*a t) μ) (m q d l : ℝ) :
    ∫ t, osc9Variation m q d l t * a t ∂μ =
      (∫ t, wr9R t*a t ∂μ) + (-d-m*q+l*m)*(∫ t, a t ∂μ) +
        (q+2*q^2/m^2-l)*(∫ t, millsL t*a t ∂μ) + (m-4*q/m)*(∫ t, millsQ t*a t ∂μ) := by
  let A := -d-m*q+l*m
  let B := q+2*q^2/m^2-l
  let C := m-4*q/m
  have he t : osc9Variation m q d l t * a t =
      wr9R t*a t + A*a t + B*(millsL t*a t) + C*(millsQ t*a t) := by
    rw [osc9Variation,osc9_coordinate,osc9F]
    unfold A B C
    ring
  simp only [he]
  have hi' := hi.const_mul A
  have hl' := hl.const_mul B
  have hq' := hq.const_mul C
  erw [integral_add ((hr.add hi').add hl') hq',integral_add (hr.add hi') hl',
    integral_add hr hi',integral_mul_left,integral_mul_left,integral_mul_left]

theorem var9_right_nonpos {g : ℝ → ℝ} {d : ℝ} (hd : HasDerivAt g d 0)
    (h : ∀ᶠ s in 𝓝[>] 0, g s ≤ g 0) : d ≤ 0 := by
  by_contra! hpos
  have hh := hd.tendsto_slope_zero_right.eventually (lt_mem_nhds hpos)
  obtain ⟨s,hs,hs',hs''⟩ := (hh.and (h.and self_mem_nhdsWithin)).exists
  change 0 < s⁻¹ • (g (0+s)-g 0) at hs
  rw [smul_eq_mul,zero_add] at hs
  exact not_lt_of_ge (mul_nonpos_of_nonneg_of_nonpos
    (inv_nonneg.mpr (mem_Ioi.mp hs'').le) (sub_nonpos.mpr hs')) hs

end Selection
