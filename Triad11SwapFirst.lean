import Triad11Swap

noncomputable section
open Real Set Filter
open scoped Topology
namespace Selection

open MeasureTheory

variable {a b c u v w k : ℝ}

set_option maxHeartbeats 550000 in
theorem triad11_log_between (t : ℝ) (hw : w ∈ Icc (0:ℝ) 1)
    (hu : u = w*a+(1-w)*b) :
    log (gaussianPhi (t-u)) - (w*log (gaussianPhi (t-a))+(1-w)*log (gaussianPhi (t-b))) ∈
      Icc 0 (w*(1-w)*(a-b)^2/2) := by
  have h1 := triad11_phi_tangents (t-u) (a-u)
  have h2 := triad11_phi_tangents (t-u) (b-u)
  rw [show t-u-(a-u) = t-a by ring] at h1
  rw [show t-u-(b-u) = t-b by ring] at h2
  have h3 : (w*(a-u)+(1-w)*(b-u))*gaussianOmega (t-u) = 0 := by rw [hu];ring
  have h4 : w*(a-u)^2+(1-w)*(b-u)^2 = w*(1-w)*(a-b)^2 := by rw [hu];ring
  exact ⟨by linarith only [h3,mul_le_mul_of_nonneg_left h1.2 hw.1,
      mul_le_mul_of_nonneg_left h2.2 (sub_nonneg.mpr hw.2)],
    by linarith only [h3,h4,mul_le_mul_of_nonneg_left h1.1 hw.1,
      mul_le_mul_of_nonneg_left h2.1 (sub_nonneg.mpr hw.2)]⟩

theorem Triad11Swap.scale (h : Triad11Swap a b c u v w k) :
    k = exp (-(w*(1-w)*(a-b)^2)) := by
  apply mul_right_cancel₀ (show triad11Scale u v c ≠ 0 from (exp_pos _).ne')
  rw [h.hk,h.hu,h.hv]
  exact (triad11_swap h.hz h.hw).hk.symm

set_option maxHeartbeats 500000 in
theorem Triad11Swap.kernel (h : Triad11Swap a b c u v w k) (t : ℝ) :
    let P := gaussianK (nearUniform 3) ![u,v,c] t
    gaussianK (nearUniform 3) ![a,b,c] t ∈ Icc (k * P) P := by
  intro P
  have hu := triad11_log_between t h.hw h.hu
  have hv := triad11_log_between t h.hw h.hv
  have hp := long_K_pos (nearUniform 3) ![a,b,c] t
  have hp' : 0 < P := long_K_pos _ _ _
  have hm : 0 < k := by rw [h.scale];exact exp_pos _
  rw [mem_Icc,← log_le_log_iff (mul_pos hm hp') hp,← log_le_log_iff hp hp',
    log_mul hm.ne' hp'.ne',h.scale,log_exp]
  unfold P
  rw [triad11_product,triad11_product,
    log_mul (mul_pos (gaussianPhi_pos _) (gaussianPhi_pos _)).ne' (gaussianPhi_pos _).ne',
    log_mul (gaussianPhi_pos _).ne' (gaussianPhi_pos _).ne',
    log_mul (mul_pos (gaussianPhi_pos _) (gaussianPhi_pos _)).ne' (gaussianPhi_pos _).ne',
    log_mul (gaussianPhi_pos _).ne' (gaussianPhi_pos _).ne']
  exact ⟨by linarith only [hu.2,hv.2],by linarith only [hu.1,hv.1]⟩

theorem Triad11Swap.positive (h : Triad11Swap a b c u v w k) {f : ℝ → ℝ}
    (hf : ∀ t, 0 ≤ f t)
    (h0 : Integrable (fun t => gaussianK (nearUniform 3) ![u,v,c] t*f t))
    (hv : Integrable (fun t => gaussianK (nearUniform 3) ![a,b,c] t*f t)) :
    let I := ∫ t, gaussianK (nearUniform 3) ![u,v,c] t*f t
    (∫ t, gaussianK (nearUniform 3) ![a,b,c] t*f t) ∈ Icc (k*I) I := by
  intro I
  constructor
  · unfold I
    rw [← integral_mul_left]
    apply integral_mono (h0.const_mul _) hv
    intro t
    dsimp only
    rw [← mul_assoc]
    exact mul_le_mul_of_nonneg_right (h.kernel t).1 (hf t)
  exact integral_mono hv h0 fun t =>
    mul_le_mul_of_nonneg_right (h.kernel t).2 (hf t)

theorem Triad11Swap.first (h : Triad11Swap a b c u v w k) (s : ℝ) :
    triad11Sym a b c s ∈ Icc (k*triad11Sym u v c s) (triad11Sym u v c s) ∧
    deriv (triad11Sym a b c) s ∈ Icc (k*deriv (triad11Sym u v c) s) (deriv (triad11Sym u v c) s) := by
  have hk (v : Triad11Vec) := momentZone_first (nearKernel triad11N v) s
  have hf (v : Triad11Vec) : deriv (gaussianJ (nearUniform 3) v) s =
      ∫ t, gaussianK (nearUniform 3) v t*(gaussianOmega (t-s)*millsL (t-s)) := (hk v).2.deriv
  constructor
  · exact h.positive (f := fun t => gaussianOmega (t-s))
      (fun _ => (gaussianOmega_pos _).le)
      (gaussianJ_kernel_integrable triad11N ![u,v,c] s) (gaussianJ_kernel_integrable triad11N _ s)
  unfold triad11Sym
  rw [hf,hf]
  exact h.positive (f := fun t => gaussianOmega (t-s)*millsL (t-s))
    (fun _ => (mul_pos (gaussianOmega_pos _) (millsL_pos _)).le) (hk ![u,v,c]).1 (hk _).1

end Selection
