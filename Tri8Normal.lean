import Tri8Compare
import ThresholdReduction

/-! Translation-free probabilities and splitting derivatives. Every
integrand below is a product of Gaussian densities and distribution
functions. At a tie no reverse hazard remains. -/
noncomputable section
open Real SharpGap ProbabilityTheory MeasureTheory
namespace Selection
variable {n : ℕ} {p v : Fin n → ℝ} {i j k : Fin n} {α d e : ℝ}

def tri8Mass (d e : ℝ) : ℝ :=
  ∫ t, gaussianPDFReal 0 1 t * gaussianPhi (t+d) * gaussianPhi (t+e)

def tri8Split (d : ℝ) : ℝ :=
  ∫ t, 2*(gaussianPDFReal 0 1 t)^2*gaussianPhi (t+d) +
    gaussianPDFReal 0 1 t*gaussianPDFReal 0 1 (t+d)*gaussianPhi t

theorem tri8_support (hn : (positiveSupport p).card = 3)
    (hi : 0 < p i) (hj : 0 < p j) (hk : 0 < p k)
    (hij : i ≠ j) (hik : i ≠ k) (hjk : j ≠ k) :
    positiveSupport p = {i,j,k} := by
  have hsub : ({i,j,k} : Finset (Fin n)) ⊆ positiveSupport p := by
    intro t ht
    simp only [Finset.mem_insert,Finset.mem_singleton] at ht
    rcases ht with rfl|rfl|rfl
    · exact mem_positiveSupport.mpr hi
    · exact mem_positiveSupport.mpr hj
    exact mem_positiveSupport.mpr hk
  exact (Finset.eq_of_subset_of_card_le hsub (by simp [hn,hij,hik,hjk])).symm

theorem tri8_factor (hn : (positiveSupport p).card = 3)
    (hi : 0 < p i) (hj : 0 < p j) (hk : 0 < p k)
    (hij : i ≠ j) (hik : i ≠ k) (hjk : j ≠ k) (v : Fin n → ℝ) (t : ℝ) :
    gaussianK p v (t+v i)*gaussianOmega t =
      gaussianPDFReal 0 1 t * gaussianPhi (t+(v i-v j)) * gaussianPhi (t+(v i-v k)) := by
  rw [gaussianK,tri8_support hn hi hj hk hij hik hjk]
  simp only [Finset.prod_insert,Finset.mem_insert,Finset.mem_singleton,hij,hik,hjk,
    or_self,not_false_eq_true,Finset.prod_singleton,add_sub_cancel_right,
    ← add_sub_assoc]
  rw [← gaussianPhi_mul_omega t]
  ring

theorem tri8_mass (hn : (positiveSupport p).card = 3)
    (hi : 0 < p i) (hj : 0 < p j) (hk : 0 < p k)
    (hij : i ≠ j) (hik : i ≠ k) (hjk : j ≠ k) (v : Fin n → ℝ) :
    gaussianJ p v (v i) = tri8Mass (v i-v j) (v i-v k) := by
  rw [gaussianJ_shifted,tri8Mass]
  apply integral_congr_ae
  filter_upwards with t
  exact tri8_factor hn hi hj hk hij hik hjk v t

theorem tri8_split (hp : Law p) (hn : (positiveSupport p).card = 3)
    (hi : 0 < p i) (hj : 0 < p j) (hk : 0 < p k)
    (hij : i ≠ j) (hik : i ≠ k) (hjk : j ≠ k) (he : v i = v j) :
    deriv (gaussianJ p v) (v i) = tri8Split (v i-v k) := by
  rw [(gaussianJ_integral_deriv hp v (v i)).2.deriv,tri8Split]
  apply integral_congr_ae
  filter_upwards with t
  rw [scoreDerivative_sum,tri8_factor hn hi hj hk hij hik hjk,gaussianReverseSum,
    tri8_support hn hi hj hk hij hik hjk]
  simp only [Finset.sum_insert,Finset.mem_insert,Finset.mem_singleton,hij,hik,hjk,
    or_self,not_false_eq_true,Finset.sum_singleton,he,sub_self,add_zero,add_sub_cancel_right]
  rw [add_sub_assoc t (v j) (v k),← gaussianPhi_mul_omega t,
    ← gaussianPhi_mul_omega (t+(v j-v k))]
  ring

theorem tri8_split_power (hp : Law p) (hn : (positiveSupport p).card = 3)
    (hi : 0 < p i) (hj : 0 < p j) (hk : 0 < p k)
    (hij : i ≠ j) (hik : i ≠ k) (hjk : j ≠ k) (he : v i = v j) (α : ℝ) :
    deriv (scorePower p v α) (v i) =
      tri8Split (v i-v k)*(α-1)*(tri8Mass 0 (v i-v k))^(α-1-1) := by
  have hd := ((gaussianJ_differentiable hp v (v i)).hasDerivAt.rpow_const
    (p := α-1) (Or.inl (gaussianJ_pos hp v (v i)).ne')).deriv
  unfold scorePower
  rw [hd,tri8_split hp hn hi hj hk hij hik hjk he,tri8_mass hn hi hj hk hij hik hjk,
    sub_eq_zero.mpr he]

end Selection
