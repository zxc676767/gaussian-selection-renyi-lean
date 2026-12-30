import Sharp10Form

/-! An upper bound on the second derivative, increasing in the
three positive moments at the right endpoint. -/
noncomputable section
open Real MeasureTheory Set Filter
open scoped Topology
namespace Selection
variable {n k : ℕ} {p v : Fin n → ℝ} {x y z κ β α : ℝ}


def sharp10Cap (a b c : ℝ) := 4*a+b+b^2+a*c+2*b*c

theorem sharp10_cap_mono {a b c d e f : ℝ} (ha : 0 ≤ a) (hb : 0 ≤ b) (hc : 0 ≤ c)
    (had : a ≤ d) (hbe : b ≤ e) (hcf : c ≤ f) :
    sharp10Cap a b c ≤ sharp10Cap d e f := by
  unfold sharp10Cap
  linarith only [had,hbe,mul_le_mul hbe hbe hb (hb.trans hbe),
    mul_le_mul had hcf hc (ha.trans had),mul_le_mul hbe hcf hc (hb.trans hbe)]

theorem sharp10_cap {A B C D E g k t : ℝ}
    (ha : 0 ≤ A) (hb : 0 ≤ B) (hc : 0 ≤ C) (hd : 0 ≤ D)
    (hd' : D ≤ 1/3) (he : |E| ≤ 3)
    (hg : g ∈ Icc (0.7698:ℝ) 0.76981) (hk : k ∈ Icc (0.04:ℝ) 0.0828)
    (ht : |t| ≤ 3) :
    sharp10Form g k A B C D E t ≤ sharp10Cap A B C := by
  have hp : 0 ≤ k := by linarith only [hk.1]
  have hq : k ≤ 0.1 := by linarith only [hk.2]
  have hw : 0 ≤ 1+(-k/2)*t^2 := by
    have h : t^2 ≤ 9 := by nlinarith only [(abs_le.mp ht).1,(abs_le.mp ht).2]
    linarith only [mul_le_mul hq h (sq_nonneg t) (by norm_num)]
  have hw' : 1+(-k/2)*t^2 ≤ 1 := by linarith only [mul_nonneg hp (sq_nonneg t)]
  have hu : A*E+(2-2*g)*(B*D)+(1-2*g)*C^2 ≤ 3*A+B/3 := by
    linarith only [mul_le_mul_of_nonneg_left (abs_le.mp he).2 ha,
      mul_le_mul_of_nonneg_right (by linarith only [hg.1] : 2-2*g ≤ 1) (mul_nonneg hb hd),
      mul_le_mul_of_nonneg_right (by linarith only [hg.1] : 1-2*g ≤ 0) (sq_nonneg C),
      mul_le_mul_of_nonneg_left hd' hb]
  have hu' := mul_le_mul hu hw' hw (by positivity)
  have hv : (2+g)*B^2 + A*C ≤ 3*B^2 + A*C :=
    add_le_add_right (mul_le_mul_of_nonneg_right (by linarith only [hg.2]) (sq_nonneg _)) _
  have hv' := mul_le_mul hq hv
    (add_nonneg (mul_nonneg (by linarith only [hg.1]) (sq_nonneg _)) (mul_nonneg ha hc)) (by norm_num)
  have hz : |(1+4*g)*(B*C)+(-1)*(A*D)| ≤ 5*(B*C)+A/3 := by
    apply (abs_add_le _ _).trans
    rw [abs_mul (1+4*g) (B*C),abs_mul (-1:ℝ) (A*D),abs_of_nonneg (mul_nonneg hb hc),abs_of_nonneg (mul_nonneg ha hd),
      abs_neg,abs_one,one_mul]
    have h : |1+4*g| ≤ 5 := by rw [abs_le]; constructor <;> linarith only [hg.1,hg.2]
    linarith only [mul_le_mul_of_nonneg_right h (mul_nonneg hb hc),
      mul_le_mul_of_nonneg_left hd' ha]
  have ht' : |k*t| ≤ 0.3 := by
    rw [abs_mul,abs_of_nonneg hp]
    linarith only [mul_le_mul hq ht (abs_nonneg _) (by norm_num)]
  have hz' := mul_le_mul ht' hz (abs_nonneg _) (by norm_num)
  rw [← abs_mul] at hz'
  unfold sharp10Form sharp10Cap
  linarith only [hu',hv',(le_abs_self _).trans hz',ha,hb,sq_nonneg B,mul_nonneg hb hc,mul_nonneg ha hc]

theorem sharp10P_inc : StrictMono sharp9P := strictMono_of_deriv_pos sharp10B_pos
theorem sharp10B_inc : StrictMono sharp10B := strictMono_of_deriv_pos sharp10C_pos
theorem sharp10C_inc : StrictMono sharp10C := strictMono_of_deriv_pos sharp10D_pos

theorem sharp10V_cap (hx : |x| ≤ 3) (hy : x ≤ y) :
    sharp10V x ≤ sharp10Cap (sharp9P y) (sharp10B y) (sharp10C y) := by
  have ha := (sharp10P_pos x).le
  have hb := (sharp10B_pos x).le
  have hc := (sharp10C_pos x).le
  exact (sharp10_cap ha hb hc (sharp10D_pos x).le (sharp10D_upper x).le
    (sharp10E_size hx) sharp10_g sharp10_k hx).trans
      (sharp10_cap_mono ha hb hc (sharp10P_inc.monotone hy)
        (sharp10B_inc.monotone hy) (sharp10C_inc.monotone hy))

end Selection
