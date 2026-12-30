import Sharp10Variation

/-! The first sample block alone suffices to extend the strict
three-label comparison to a span of one two-hundredth. -/
noncomputable section
open Real MeasureTheory Set Filter
open scoped Topology
namespace Selection
variable {n k : ℕ} {p v : Fin n → ℝ} {x y z κ β α : ℝ}


open SharpGap

theorem sharp10_radius (hx : |x| ≤ 0.005) :
    x^2/12000 ≤ sharp10F x := by
  have h := sharp10_remainder sharp10F_deriv sharp10U_deriv (fun _ => sharp10V_tight)
    (show |x| ≤ 0.01 by linarith only [hx])
  rw [sharp10F_zero,sharp10U_zero,zero_mul,sub_zero,sub_zero] at h
  apply le_trans _ h
  rw [div_eq_inv_mul]
  exact mul_le_mul_of_nonneg_right (by linarith only [sharp10_V_origin,hx]) (sq_nonneg x)

theorem sharp10_radius_strict (hx : |x| ≤ 0.005) (hne : x ≠ 0) : 0 < sharp10F x :=
  lt_of_lt_of_le (by positivity) (sharp10_radius hx)

theorem sharp10_radius_test : Sharp9Test sharp9Kappa (triadOrder-1) 0.005 := by
  refine ⟨by linarith only [sharp10_k.1],by linarith only [sharp10_k.2],?_⟩
  intro t ht
  exact le_trans (by positivity : 0 ≤ t^2/12000) (sharp10_radius (abs_le.mpr ⟨ht.1.le,by linarith only [ht.2]⟩))

theorem sharp10_radius_secant {i j l : Fin n} (hα : triadOrder ≤ α) (hp : Law p)
    (hn : (positiveSupport p).card = 3) (hi : 0 < p i) (hj : 0 < p j) (hl : 0 < p l)
    (hij : i ≠ j) (hil : i ≠ l) (hjl : j ≠ l)
    (h2 : v l ≤ v j) (h1 : v j ≤ v i) (h3 : v l < v i) (hs : v i-v l ≤ 0.005) :
    0 < divided (scorePower p v α) (v i) (v j) - divided (scorePower p v α) (v j) (v l) :=
  sharp9_small (sharp9_monotone sharp10_radius_test (by norm_num)
    (sub_le_sub_right hα 1)) (by norm_num)
    (by linarith only [triad_interval.1,hα]) hp hn hi hj hl hij hil hjl h1 h2 h3 hs

end Selection
