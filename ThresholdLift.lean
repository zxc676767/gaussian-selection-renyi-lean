import ThresholdPair
import ThresholdWeight

import ThresholdGaussian

import ThresholdBinary
import OmegaRatio

noncomputable section
open Real Selection MeasureTheory ProbabilityTheory
namespace SharpGap

def pairKernel (a b t : ℝ) := gaussianPDFReal 0 1 (t-a)*gaussianPhi (t-b)

theorem pairKernel_eq (a b t : ℝ) : pairKernel a b t = cross (a-b) (t-a) := by
  rw [cross,pairKernel,show t-a+(a-b) = t-b by ring]

theorem pairKernel_integrable (a b : ℝ) : Integrable (pairKernel a b) := by
  apply ((cross_integrable (a-b)).comp_add_right (-a)).congr
  filter_upwards with t
  exact (pairKernel_eq a b t).symm

theorem pairKernel_mass (a b : ℝ) : (∫ t, pairKernel a b t) = pairWin (a-b) := by
  simp_rw [pairKernel_eq]
  exact integral_sub_right_eq_self _ _

theorem pairKernel_ratio {a b x y : ℝ} (hab : b < a) (hxy : x < y) :
    pairKernel a b x * pairKernel b a y ≤ pairKernel b a x * pairKernel a b y := by
  have h := omegaRatio_anti (neg_lt_neg hab) hxy
  change gaussianOmega (y + -b) / gaussianOmega (y + -a) <
    gaussianOmega (x + -b) / gaussianOmega (x + -a) at h
  simp only [← sub_eq_add_neg, div_lt_div_iff₀ (gaussianOmega_pos _) (gaussianOmega_pos _)] at h
  unfold gaussianOmega at h
  have h1 := gaussianPhi_pos (x-a)
  have h2 := gaussianPhi_pos (x-b)
  have h3 := gaussianPhi_pos (y-a)
  have h4 := gaussianPhi_pos (y-b)
  field_simp at h
  rw [div_lt_div_iff₀ (mul_pos h4 h1) (mul_pos h2 h3)] at h
  unfold pairKernel
  linarith

variable {n : ℕ} {p : Fin n → ℝ} {i j : Fin n}

def restWeight (p v : Fin n → ℝ) (i j : Fin n) (t : ℝ) :=
  ∏ k ∈ ((positiveSupport p).erase i).erase j, gaussianPhi (t-v k)

theorem restWeight_mono (p v : Fin n → ℝ) (i j : Fin n) :
    Monotone (restWeight p v i j) := by
  intro x y h
  exact Finset.prod_le_prod (fun _ _ => (gaussianPhi_pos _).le)
    (fun _ _ => gaussianPhi_mono (by linarith))

theorem pairKernel_rest (v : Fin n → ℝ) (hi : 0 < p i) (hj : 0 < p j)
    (hne : i ≠ j) (t : ℝ) :
    pairKernel (v i) (v j) t * restWeight p v i j t =
    gaussianK p v t * gaussianOmega (t - v i) := by
  rw [gaussianK_mul_omega hi,pairKernel,restWeight,
    ← Finset.mul_prod_erase ((positiveSupport p).erase i) _ (Finset.mem_erase.mpr
      ⟨hne.symm,mem_positiveSupport.mpr hj⟩),mul_assoc]

variable {v : Fin n → ℝ}

theorem ratio_comparison (hp : Law p) (hi : 0 < p i) (hj : 0 < p j) (hij : v j < v i) :
    gaussianPhi ((v i-v j)/√2) / gaussianPhi (-((v i-v j)/√2)) ≤
      gaussianJ p v (v i) / gaussianJ p v (v j) := by
  have hn : i ≠ j := by intro e; subst j; exact lt_irrefl _ hij
  let h := restWeight p v i j
  have eq1 : (fun t => pairKernel (v i) (v j) t * h t) =
      fun t => gaussianK p v t * gaussianOmega (t-v i) :=
    funext (pairKernel_rest v hi hj hn)
  have eq2 : (fun t => pairKernel (v j) (v i) t * h t) =
      fun t => gaussianK p v t * gaussianOmega (t-v j) := by
    funext t
    rw [← pairKernel_rest v hj hi hn.symm]
    simp only [h,restWeight,Finset.erase_right_comm (s := positiveSupport p) (a := i) (b := j)]
  have h1 : Integrable (fun t => pairKernel (v i) (v j) t * h t) := by
    rw [eq1]; exact gaussianJ_kernel_integrable hp v _
  have h2 : Integrable (fun t => pairKernel (v j) (v i) t * h t) := by
    rw [eq2]; exact gaussianJ_kernel_integrable hp v _
  have hc := weight_favoured (pairKernel_integrable _ _) (pairKernel_integrable _ _)
    h1 h2 (fun _ _ hxy => pairKernel_ratio hij hxy) (restWeight_mono _ _ _ _)
  rw [pairKernel_mass, pairKernel_mass, pairWin_eq, pairWin_eq,
    show v j-v i = -(v i-v j) by ring, neg_div, eq1, eq2] at hc
  rw [div_le_div_iff₀ (gaussianPhi_pos _) (gaussianJ_pos hp v _),mul_comm (gaussianJ p v (v i))]
  exact hc

theorem common_score_lower (hp : Law p) (hi : 0 < p i) (hj : 0 < p j) (hij : v j < v i) :
    gaussianOddsRate (v i-v j) ≤
      log (gaussianJ p v (v i) / gaussianJ p v (v j)) / (v i-v j) := by
  rw [gaussianOddsRate,if_neg (sub_pos.mpr hij).ne',logOdds]
  exact div_le_div_of_nonneg_right (log_le_log (div_pos (gaussianPhi_pos _)
    (gaussianPhi_pos _)) (ratio_comparison hp hi hj hij)) (sub_pos.mpr hij).le


theorem face_outergap (hp : Law p) (hi : 0 < p i) (hj : 0 < p j)
    (hij : v j < v i) {e : ℝ} (he : 0 ≤ e) (hde : 9/2 ≤ v i - v j + e) :
    let d := v i-v j
    let s := log (gaussianJ p v (v i) / gaussianJ p v (v j))/d
    fall e ((23/100)*(s+d/2+e/2)) < rise d ((23/100)*s) :=
  gaussian_outergap (sub_pos.mpr hij).le he hde (common_score_lower hp hi hj hij)

end SharpGap
