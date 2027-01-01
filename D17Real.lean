import D17Moment
import Tri8Closed

noncomputable section
open Real MeasureTheory ProbabilityTheory
namespace Selection

theorem d17_deriv (v : Fin 3 → ℝ) {i j k : Fin 3}
    (hij : i ≠ j) (hik : i ≠ k) (hjk : j ≠ k) :
    deriv (gaussianJ triadLaw v) (v i) = d17g (v i-v j) (v i-v k) := by
  obtain ⟨_,hd⟩ := momentZone_first (nearKernel triadLaw_prob v) (v i)
  change deriv (momentZoneJ (gaussianK triadLaw v)) (v i) = _
  rw [hd.deriv,d17g]
  conv_lhs => rw [← integral_add_right_eq_self _ (v i)]
  apply integral_congr_ae
  filter_upwards with t
  rw [add_sub_cancel_right,←mul_assoc,tri8_factor tri8_card (tri8_pos i)
    (tri8_pos j) (tri8_pos k) hij hik hjk,d17Weight]
  ring

theorem d17_j (v : Fin 3 → ℝ) {i j k : Fin 3}
    (hij : i ≠ j) (hik : i ≠ k) (hjk : j ≠ k) :
    gaussianJ triadLaw v (v i) = tri8Prob (v i-v j) (v i-v k) := by
  rw [tri8_mass tri8_card (tri8_pos i) (tri8_pos j) (tri8_pos k) hij hik hjk v,
    tri8_mass_eval]

theorem d17_total (v : Fin 3 → ℝ) :
    (∑ i, gaussianJ triadLaw v (v i)) = 1 := by
  simp_rw [fun i => (pickMass_gaussianJ (tri8_pos i) v).symm]
  exact pickMass_sum _ (rule_measurable (fun j => measurable_pi_apply j) _ _)

theorem d17_split (b : ℝ) : d17g 0 b = 2*tri8Weight 0 b + tri8Weight b 0 := by
  let v : Fin 3 → ℝ := ![0,0,-b]
  have h := tri8_split triadLaw_prob tri8_card (tri8_pos 0) (tri8_pos 1) (tri8_pos 2)
    (by decide) (by decide) (by decide) (show v 0 = v 1 by rfl)
  rw [d17_deriv v (j := 1) (k := 2) (by decide) (by decide) (by decide),
    show v 0-v 1 = 0 by exact sub_self _,show v 0-v 2 = b by
      change (0:ℝ)- -b = b; ring,tri8_split_eval] at h
  exact h

theorem d17_g_swap (a b : ℝ) : d17g a b = d17g b a := by
  unfold d17g
  apply integral_congr_ae
  filter_upwards with t
  ring

end Selection