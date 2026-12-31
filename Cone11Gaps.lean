import Inter11Ratio

noncomputable section
open Set Real MeasureTheory ProbabilityTheory Filter
open scoped Topology
namespace Selection

variable {p q x y β Λ : ℝ}

theorem cone11_gaps (h4 : 4 ≤ y) (hcone : 3*y ≤ q+4.3) (hu : q ≤ 9) :
    7.7 ≤ q ∧ y ≤ 0.52*q ∧ y ≤ 4.44 ∧ y^2 ≤ 2.19*q := by
  have hq : 7.7 ≤ q := by linarith only [h4,hcone]
  refine ⟨hq,by linarith only [hq,hcone],by linarith only [hu,hcone],?_⟩
  have hy : 0 ≤ y := by linarith only [h4]
  linarith only [hq,hu,pow_le_pow_left₀ (by positivity) hcone 2,
    mul_nonneg (sub_nonneg.mpr hq) (sub_nonneg.mpr hu)]

theorem cone11_rise (hq : 7.7 ≤ q) : 320*(1+(3*q/4-5.775)) ≤ exp (3*q/4) := by
  have he : (320:ℝ) ≤ exp 5.775 := by
    have h := pow_le_pow_left₀ (by norm_num : (0:ℝ) ≤ 2.718)
      (show (2.718:ℝ) ≤ exp 1 by linarith only [exp_one_gt_d9]) 5
    have h1 : (2.16:ℝ) ≤ exp 0.775 :=
      le_trans (by norm_num [SharpGap.num,SharpGap.den]) (SharpGap.pade_exp _)
    have hh := mul_le_mul h h1 (by norm_num) (by positivity)
    rw [←exp_nat_mul,←exp_add,show ↑(5:ℕ)*(1:ℝ)+0.775 = 5.775 by norm_num] at hh
    linarith only [hh]
  rw [add_comm 1]
  have h := mul_le_mul he (add_one_le_exp (3*q/4-5.775)) (by linarith only [hq]) (exp_pos _).le
  rwa [←exp_add,show 5.775+(3*q/4-5.775)=3*q/4 by ring] at h

theorem cone11_narrow (hq : 7.7 ≤ q) (hu : q ≤ 9) (hcone : 3*y ≤ q+4.3) (hx : 0 < x)
    (he : exp (3*q/4) ≤ 1+y/x*(2+q)) : x ≤ 0.125 := by
  have hm := (cone11_rise hq).trans he
  rw [div_mul_eq_mul_div] at hm
  have hh := (le_div_iff₀ hx).mp
    (show 320*(1+(3*q/4-5.775))-1 ≤ y*(2+q)/x by linarith only [hm])
  by_contra! hbad
  linarith only [hh,hq,hu,
    mul_le_mul_of_nonneg_left hbad.le (show 0 ≤ 320*(1+(3*q/4-5.775))-1 by linarith only [hq]),
    mul_le_mul_of_nonneg_right hcone (show 0 ≤ 2+q by linarith only [hq]),
    mul_nonneg (sub_nonneg.mpr hq) (sub_nonneg.mpr hu)]

end Selection
