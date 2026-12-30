import TiltEnvelope
import FisherWeight

/-! The logarithmic envelope for the actual Gaussian product, at arbitrary
centres. The four indices need not be the four highest labels. -/
noncomputable section
open Real Set
namespace Selection

theorem tilt_midpoint (a b : ℝ) :
    2*gaussianOmega ((a+b)/2) ≤ gaussianOmega a + gaussianOmega b := by
  linarith only [long_omega_tangent ((a+b)/2) a,long_omega_tangent ((a+b)/2) b]

theorem tilt_four_bound (a b c d z t : ℝ)
    (hz : 6*z ≤ 2*a+2*b+c+d) (hab : 2*z ≤ a+b) :
    tiltEnv t * gaussianOmega t ≤ gaussianOmega (z+t-a) + gaussianOmega (z+t-b)
       + gaussianOmega (z+t-c) + gaussianOmega (z+t-d) := by
  let u := (a+b)/2-z
  have hu := tiltEnv_le t (show 0 ≤ u by unfold u; linarith)
  rw [tiltPair, le_div_iff₀ (gaussianOmega_pos t)] at hu
  have hcd := gaussianOmega_strictAnti.antitone
    (show ((z+t-c)+(z+t-d))/2 ≤ t+2*u by unfold u;linarith)
  rw [show t-u = ((z+t-a)+(z+t-b))/2 by unfold u;ring] at hu
  linarith only [hu,hcd,tilt_midpoint (z+t-a) (z+t-b),tilt_midpoint (z+t-c) (z+t-d)]

variable {n : ℕ} {p v : Fin n → ℝ} {i j k l : Fin n}

theorem tilt_shift_log (p v : Fin n → ℝ) (z t : ℝ) :
    HasDerivAt (fun x => log (gaussianK p v (z+x))) (gaussianReverseSum p v (z+t)) t := by
  have h := ((fisher_K_deriv p v (z+t)).log (long_K_pos p v _).ne').comp t
    ((hasDerivAt_id' t).const_add z)
  simpa only [Function.comp_def,mul_one,mul_div_cancel_left₀ _ (long_K_pos p v _).ne'] using h

theorem tilt_log_envelope (hi : 0 < p i) (hj : 0 < p j) (hk : 0 < p k) (hl : 0 < p l)
    (hij : i ≠ j) (hik : i ≠ k) (hil : i ≠ l)
    (hjk : j ≠ k) (hjl : j ≠ l) (hkl : k ≠ l)
    {z : ℝ} (hz : 6*z ≤ 2*v i+2*v j+v k+v l) (hab : 2*z ≤ v i+v j) (t : ℝ) :
    tiltEnv t * gaussianOmega t ≤ deriv (fun x => log (gaussianK p v (z+x))) t := by
  rw [(tilt_shift_log p v z t).deriv]
  let s : Finset (Fin n) := {i,j,k,l}
  have hsub : s ⊆ positiveSupport p := by
    intro r hr
    simp only [s,Finset.mem_insert,Finset.mem_singleton] at hr
    rw [mem_positiveSupport]
    rcases hr with rfl|rfl|rfl|rfl <;> assumption
  unfold gaussianReverseSum
  refine le_trans ?_ (Finset.sum_le_sum_of_subset_of_nonneg hsub
    (fun _ _ _ => (gaussianOmega_pos _).le))
  simp [s,hij,hik,hil,hjk,hjl,hkl,add_assoc]
  simpa only [add_assoc] using tilt_four_bound _ _ _ _ _ t hz hab

theorem tilt_triple_envelope (hi : 0 < p i) (hj : 0 < p j) (hk : 0 < p k) (hl : 0 < p l)
    (hij : i ≠ j) (hik : i ≠ k) (hil : i ≠ l)
    (hjk : j ≠ k) (hjl : j ≠ l) (hkl : k ≠ l)
    (hki : v k ≤ v i) (hkj : v k ≤ v j) (hkl' : v k ≤ v l) (t : ℝ) :
    tiltEnv t * gaussianOmega t ≤
      deriv (fun x => log (gaussianK p v ((v i + v j + v k)/3 + x))) t :=
  tilt_log_envelope hi hj hk hl hij hik hil hjk hjl hkl (by linarith) (by linarith) _

end Selection
