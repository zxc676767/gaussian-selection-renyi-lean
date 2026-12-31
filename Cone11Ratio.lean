import Inter11Ratio
import Rank8Scalar
noncomputable section
open Real Set Profiles
namespace Selection

variable {p q x y b β Λ : ℝ}

theorem cone11_pade (hp : 0 < p) (hu : p ≤ 0.15) :
    p*(exp p+1.005) ≤ 2.01*(exp p-1) := by
  have hh : 2.01+1.005*p ≤ (2.01-p)*(SharpGap.num p/SharpGap.den p) := by
    rw [←mul_div_assoc,le_div_iff₀ (SharpGap.den_pos _)]
    unfold SharpGap.num SharpGap.den
    linarith only [hp,sq_nonneg p,
      mul_le_mul_of_nonneg_left (pow_le_pow_left₀ hp.le hu 2) hp.le,
      mul_le_mul_of_nonneg_left (pow_le_pow_left₀ hp.le hu 3) hp.le]
  linarith only [hh.trans (mul_le_mul_of_nonneg_left (SharpGap.pade_exp p)
    (show 0 ≤ 2.01-p by linarith only [hu]))]

theorem cone11_ratio (hp : 0 < p) (hq : 6 ≤ q) (hx : 0 < x) (h45 : x ≤ 0.125)
    (hb : 0 < β) (hb' : β ≤ 0.25) (h0 : 0 < b)
    (hn : b*exp p+b+b*exp (-q) = 1)
    (hh : b*exp p-b ≤ 0.566*x) :
    0.46 ≤ b ∧ exp (β*p)-1 ≤ 1.16*β*x := by
  have he := inter11_exp_five hq
  have h1 := mul_le_mul_of_nonneg_left he h0.le
  have hl : 0.46 ≤ b := by linarith only [hh,hn,h1,h45]
  have he' : exp p ≤ 1.155 := by
    apply le_of_mul_le_mul_left _ h0
    linarith only [hh,h45,hn,h1]
  have hu : p ≤ 0.15 := by
    have ht := SharpGap.pade_exp 0.15
    apply exp_le_exp.mp
    exact he'.trans ((show (1.155:ℝ) ≤ SharpGap.num 0.15/SharpGap.den 0.15 by
      norm_num [SharpGap.num, SharpGap.den]).trans ht)
  have hp' : p ≤ 1.138*x := by
    have ha := mul_le_mul_of_nonneg_left (cone11_pade hp hu) h0.le
    have ht : 1 ≤ b*(exp p+1.005) := by linarith only [hn,h1]
    linarith only [ha,mul_le_mul_of_nonneg_left ht hp.le,hx,hh]
  have hz : β*p ≤ 0.0375 := by linarith only [mul_le_mul hb' hu hp.le (by norm_num)]
  have ht := inter11_exp_upper (mul_pos hb hp).le (by linarith only [hz])
  refine ⟨hl,ht.trans ?_⟩
  rw [div_le_iff₀ (by linarith only [hz])]
  linarith only [mul_le_mul_of_nonneg_left hp' hb.le,
    mul_le_mul_of_nonneg_left hz (mul_pos hb hx).le,mul_pos hb hx]

end Selection
