import Cone11Shift
import ThresholdLift

noncomputable section
open Real Set MeasureTheory ProbabilityTheory
namespace Selection
open SharpGap

theorem cone11_pair {n : ℕ} {p v : Fin n → ℝ} {i j k : Fin n}
    (hp : Law p) (hi : 0 < p i) (hj : 0 < p j) (hk : 0 < p k)
    (hij : i ≠ j) (hik : i ≠ k) (hjk : j ≠ k) {x y : ℝ}
    (hi' : v i = v j+y+x) (hk' : v k = v j+y) :
    gaussianJ p v (v j) ≤
      (0.4/1.5)*exp (2.125-1.5*(x+y))*gaussianPhi ((1.5-y)/√2) := by
  let b := (0.4/1.5)*exp (2.125-1.5*(x+y))
  let w := v j+1.5
  have hid (t : ℝ) : gaussianPDFReal 0 1 (t-v j) *
      (0.4/1.5*exp (1.5*(t-v i)+1.5^2/2-(1.5-1)^2/2)) =
      b * gaussianPDFReal 0 1 (t-w) := by
    simp only [strong_pdf_id,hi',b,w]
    rw [mul_mul_mul_comm,← exp_add,mul_mul_mul_comm (0.4/1.5),← exp_add]
    ring_nf
  have hm : (∫ t, b*pairKernel w (v k) t) = b * gaussianPhi ((1.5-y)/√2) := by
    rw [integral_mul_left,pairKernel_mass,pairWin_eq,show w-v k = 1.5-y by
      unfold w; rw [hk'];ring]
  refine le_trans ?_ hm.le
  apply integral_mono (gaussianJ_kernel_integrable hp v _) ((pairKernel_integrable w (v k)).const_mul b)
  intro t
  dsimp only
  have hmi := Finset.mem_erase.mpr ⟨hij,mem_positiveSupport.mpr hi⟩
  have hmk : k ∈ ((positiveSupport p).erase j).erase i :=
    Finset.mem_erase.mpr ⟨hik.symm,Finset.mem_erase.mpr ⟨hjk.symm,mem_positiveSupport.mpr hk⟩⟩
  rw [gaussianK_mul_omega hj, ← Finset.mul_prod_erase _ _ hmi,
    ← Finset.mul_prod_erase _ _ hmk, ← mul_assoc (gaussianPhi (t-v i)),pairKernel,
    ← mul_assoc b,←hid,mul_assoc (gaussianPDFReal 0 1 (t-v j)) (0.4/1.5*exp _)]
  apply mul_le_mul_of_nonneg_left _ (gaussianPDFReal_nonneg _ _ _)
  apply le_trans (mul_le_of_le_one_right
    (mul_pos (gaussianPhi_pos _) (gaussianPhi_pos _)).le
    (Finset.prod_le_one (fun _ _ => (gaussianPhi_pos _).le) (fun _ _ => gaussianPhi_le_one _)))
  exact mul_le_mul_of_nonneg_right
    (cone11_shift _ (by norm_num : (0:ℝ)<1.5) (by norm_num : (1:ℝ) ≤ 1.5)
      (by linarith only [strong_omega_neg_one])) (gaussianPhi_pos _).le

end Selection
