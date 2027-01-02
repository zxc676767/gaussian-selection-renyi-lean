import Run18ScoreMeanShift
import Run18QuantileLawResult

/-! The additive error after multiplying the score by its price gap still tends to zero. -/
noncomputable section
open SharpGap MeasureTheory ProbabilityTheory Real Set Filter
open scoped Topology
namespace Selection

variable {n : ℕ} {p v : Fin n → ℝ} {i j k : Fin n} {a h x u t y z d : ℝ}
variable {ι : Type*} {F : Filter ι} {f g : ι → ℝ}

def scorelim18R (n : ℕ) (x : ℝ) :=
  x*exp (4-x)*(1+(n:ℝ)*(x/2+2+√(2*log (↑(n-1 : ℕ):ℝ))))

theorem scorelim18_decay (n : ℕ) : Tendsto (scorelim18R n) atTop (𝓝 0) := by
  have ht (q : ℕ) : Tendsto (fun x : ℝ => x^q * exp (-x)) atTop (𝓝 0) := by
    simpa only [Real.rpow_natCast,neg_mul,one_mul] using
      tendsto_rpow_mul_exp_neg_mul_atTop_nhds_zero (q:ℝ) 1 zero_lt_one
  have hs := ((ht 2).mul_const ((n:ℝ)/2)).add
    ((ht 1).mul_const (1+(n:ℝ)*(2+√(2*log (↑(n-1 : ℕ):ℝ)))))
  have hu := hs.const_mul (exp 4)
  rw [zero_mul,zero_mul,add_zero,mul_zero] at hu
  apply hu.congr'
  filter_upwards with x
  dsimp only [scorelim18R]
  rw [sub_eq_add_neg,exp_add]
  ring

def scorelim18P (z : ℝ) := quant18X z * (quant18H z / √2)

theorem scorelim18_cap (hx : 0 ≤ x) (hz : 0 < z)
    (hp : exp (-z) ≤ scoreodds18B x) : x*scoremean18S x ≤ scorelim18P z := by
  have hq := gaussianPhi_strict.le_iff_le.mp ((quant18_cdf hz).trans_le hp)
  have hr : 0 < √(2:ℝ) := by positivity
  have hb := (le_div_iff₀ hr).mp hq
  have hl : x ≤ quant18X z := by
    rw [quant18X]
    linarith only [hb]
  have hu : scoremean18S x ≤ quant18H z / √2 :=
    div_le_div_of_nonneg_right (gaussianOmega_strictAnti.antitone hq) hr.le
  exact mul_le_mul hl hu (div_pos (gaussianOmega_pos _) hr).le (hx.trans hl)

end Selection
