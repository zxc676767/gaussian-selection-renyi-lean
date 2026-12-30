import Sharp10Fourth

/-! Explicit second derivative of the unscaled margin. -/
noncomputable section
open Real MeasureTheory Set Filter
open scoped Topology
namespace Selection
variable {n k : ℕ} {p v : Fin n → ℝ} {x y z κ β α : ℝ}


def sharp10g : ℝ := 1-(triadOrder-1)
def sharp10F := tiltMargin sharp9P (triadOrder-1) sharp9Kappa
def sharp10U := sharp9Prime sharp9P sharp10g sharp9Kappa

def sharp10Form (g k A B C D E t : ℝ) :=
  (A*E+(2-2*g)*(B*D)+(1-2*g)*C^2)*(1+(-k/2)*t^2) +
    k*((2+g)*B^2+A*C) + k*t*((1+4*g)*(B*C)+(-1)*(A*D))

def sharp10V (t : ℝ) := sharp10Form sharp10g sharp9Kappa
  (sharp9P t) (sharp10B t) (sharp10C t) (sharp10D t) (sharp10E t) t

theorem sharp10_g : sharp10g ∈ Icc (0.7698:ℝ) 0.76981 := sharp9_enclosures.2.2.2
theorem sharp10_k : sharp9Kappa ∈ Icc (0.04:ℝ) 0.0828 :=
  ⟨sharp9_critical.1.le,sharp9_cubic_kappa.le⟩

theorem sharp10F_deriv (t : ℝ) : HasDerivAt sharp10F (sharp10U t) t :=
  sharp9_margin_deriv sharp10P_diff sharp10B_diff sharp10C_diff _ _ _

theorem sharp10F_zero : sharp10F 0 = 0 := by
  simp only [sharp10F,tiltMargin,sharp9_P0,sharp9_P2,sharp9_P1]
  linarith only [sharp9_D0]

theorem sharp10U_zero : sharp10U 0 = 0 := by
  have hm : IsLocalMin sharp10F 0 := by
    obtain ⟨r,hr,hc⟩ := sharp9_critical.2.2
    show ∀ᶠ t in 𝓝 (0:ℝ), sharp10F 0 ≤ sharp10F t
    filter_upwards [Ioo_mem_nhds (neg_neg_of_pos hr.1)
      (by linarith only [hr.1] : 0 < 2*r/3)] with t ht
    exact sharp10F_zero.trans_le (hc.2.2 t ht)
  exact hm.hasDerivAt_eq_zero (sharp10F_deriv 0)

theorem sharp10U_deriv (t : ℝ) : HasDerivAt sharp10U (sharp10V t) t := by
  have hA : HasDerivAt sharp9P (sharp10B t) t := (sharp10P_diff t).hasDerivAt
  have hB : HasDerivAt sharp10B (sharp10C t) t := (sharp10B_diff t).hasDerivAt
  have hC : HasDerivAt sharp10C (sharp10D t) t := (sharp10C_diff t).hasDerivAt
  have hD : HasDerivAt sharp10D (sharp10E t) t := (sharp10D_diff t).hasDerivAt
  have hi := hasDerivAt_id' t
  have hw := (((hi.pow 2).const_mul sharp9Kappa).div_const 2).const_sub (1:ℝ)
  convert ((((hA.mul hD).add ((hB.mul hC).const_mul (1-2*sharp10g))).mul hw).add
    (((hA.mul hB).add ((hi.const_mul (1+sharp10g)).mul (hB.pow 2))).const_mul sharp9Kappa)) using 1
  unfold sharp10V sharp10Form
  norm_num
  ring

theorem sharp10V_zero : sharp10V 0 = sharp9Curvature sharp10g sharp9Kappa
    (3/(4*√π)) (9/(4*π*√3)) (6*(∫ x, sharp9W x)-(3/(4*√π))/2)
    (9*(∫ x, sharp9K x)-15/2*(∫ x, sharp9A 0 x)) := by
  unfold sharp10V sharp10Form sharp10E sharp10D sharp10C sharp10B sharp9Curvature
  rw [sharp9_P0,sharp9_P4.deriv,sharp9_P3,sharp9_P2,sharp9_P1]
  ring

end Selection
