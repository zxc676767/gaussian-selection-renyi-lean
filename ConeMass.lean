import MillsConclusion
import TriadMomentsBase

/-! A label facing two alternatives at least y units above it has a
Gaussian winning probability at most exp(-y²/3)/3. -/
noncomputable section
open Real MeasureTheory ProbabilityTheory
namespace Selection

theorem cone_phi_shift (s u : ℝ) (hu : 0 ≤ u) :
    gaussianPhi (s-u) ≤ exp (u*s-u^2/2) * gaussianPhi s := by
  have hm : StrictMono (fun t : ℝ => log (gaussianPhi t) + t^2/2) := by
    apply strictMono_of_deriv_pos
    intro t
    have hd : HasDerivAt (fun z => log (gaussianPhi z)) (gaussianOmega t) t :=
      (gaussianPhi_deriv t).log (gaussianPhi_pos t).ne'
    rw [(hd.add (((hasDerivAt_id' t).pow 2).div_const 2)).deriv]
    have hp := millsL_pos t
    unfold millsL at hp
    norm_num
    linarith
  rw [← log_le_log_iff (gaussianPhi_pos _) (mul_pos (exp_pos _) (gaussianPhi_pos _)),
    log_mul (exp_pos _).ne' (gaussianPhi_pos _).ne', log_exp]
  linarith [hm.monotone (sub_le_self s hu)]

theorem cone_density (s y : ℝ) (hy : 0 ≤ y) :
    gaussianPDFReal 0 1 (s+2*y/3) * (gaussianPhi (s-y/3))^2 ≤
      exp (-(y^2)/3) * (gaussianPDFReal 0 1 s * (gaussianPhi s)^2) := by
  have h := pow_le_pow_left₀ (gaussianPhi_pos (s-y/3)).le
    (cone_phi_shift s (y/3) (by positivity)) 2
  refine (mul_le_mul_of_nonneg_left h (gaussianPDFReal_nonneg 0 1 _)).trans_eq ?_
  simp only [gaussianPDFReal, NNReal.coe_one, mul_one, sub_zero, mul_pow]
  have he : exp (-(s+2*y/3)^2/2) * (exp (y/3*s-(y/3)^2/2))^2 =
      exp (-(y^2)/3) * exp (-(s^2)/2) := by
    rw [sq (exp _), ← exp_add, ← exp_add, ← exp_add]
    congr 1
    ring
  calc
    _ = (√(2*π))⁻¹ * (exp (-(s+2*y/3)^2/2) * (exp (y/3*s-(y/3)^2/2))^2) *
        (gaussianPhi s)^2 := by ring
    _ = _ := by rw [he]; ring

variable {n : ℕ} {p v : Fin n → ℝ} {i j k : Fin n}

theorem cone_kernel (hi : 0 < p i) (hj : 0 < p j) (hk : 0 < p k)
    (hij : i ≠ j) (hik : i ≠ k) (hjk : j ≠ k) {y : ℝ}
    (hi' : v j + y ≤ v i) (hk' : v j + y ≤ v k) (t : ℝ) :
    gaussianK p v t * gaussianOmega (t-v j) ≤
      gaussianPDFReal 0 1 (t-v j) * (gaussianPhi (t-v j-y))^2 := by
  have hmi := Finset.mem_erase.mpr ⟨hij,mem_positiveSupport.mpr hi⟩
  have hmk : k ∈ ((positiveSupport p).erase j).erase i :=
    Finset.mem_erase.mpr ⟨hik.symm,Finset.mem_erase.mpr ⟨hjk.symm,mem_positiveSupport.mpr hk⟩⟩
  rw [gaussianK_mul_omega hj, ← Finset.mul_prod_erase _ _ hmi,
    ← Finset.mul_prod_erase _ _ hmk, ← mul_assoc (gaussianPhi (t-v i)), sq]
  apply mul_le_mul_of_nonneg_left _ (gaussianPDFReal_nonneg _ _ _)
  apply le_trans (mul_le_of_le_one_right
    (mul_pos (gaussianPhi_pos _) (gaussianPhi_pos _)).le
    (Finset.prod_le_one (fun _ _ => (gaussianPhi_pos _).le) (fun _ _ => gaussianPhi_le_one _)))
  exact mul_le_mul (gaussianPhi_mono (by linarith)) (gaussianPhi_mono (by linarith))
    (gaussianPhi_pos _).le (gaussianPhi_pos _).le

theorem cone_mass (hp : Law p) (hi : 0 < p i) (hj : 0 < p j) (hk : 0 < p k)
    (hij : i ≠ j) (hik : i ≠ k) (hjk : j ≠ k) {y : ℝ} (hy : 0 ≤ y)
    (hi' : v j + y ≤ v i) (hk' : v j + y ≤ v k) :
    gaussianJ p v (v j) ≤ exp (-(y^2)/3) * (1/3) := by
  let a := v j + 2*y/3
  have ht : Integrable (fun s => gaussianPDFReal 0 1 s * (gaussianPhi s)^2) := by
    simpa only [sq, mul_assoc] using triad_mul_phi_integrable
      (triad_mul_phi_integrable (integrable_gaussianPDFReal 0 1))
  rw [gaussianJ, ← integral_add_right_eq_self _ a, ← triad_integral_pdf_Phi_sq,
    ← integral_mul_left]
  apply integral_mono ((gaussianJ_kernel_integrable hp v (v j)).comp_add_right a)
    (ht.const_mul _)
  intro s
  apply (cone_kernel hi hj hk hij hik hjk hi' hk' (s+a)).trans
  rw [show s+a-v j = s+2*y/3 by unfold a; ring,
    show s+2*y/3-y = s-y/3 by ring]
  exact cone_density s y hy

end Selection
