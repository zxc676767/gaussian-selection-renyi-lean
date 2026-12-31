import Anchor11Entropy
import Orbit11Offset

/-! Uniform separation of the angular parameter from zero below the binary entropy anchor. -/
noncomputable section
open Real Set Filter
open scoped Topology
namespace Selection

open Profiles
variable {α β p q D a b c : ℝ}

theorem anchor11_exp192 : exp (21/4) < 192 := by
  have hh : exp (21/4)^4 < (192:ℝ)^4 := by
    rw [←exp_nat_mul,show (↑(4:ℕ):ℝ)*(21/4) = (↑(21:ℕ):ℝ)*1 by norm_num,
      exp_nat_mul]
    exact lt_of_le_of_lt (pow_le_pow_left₀ (exp_pos 1).le exp_one_lt_d9.le 21) (by norm_num)
  by_contra! hn
  exact hh.not_le (pow_le_pow_left₀ (by norm_num) hn 4)

theorem anchor11_angle_poly (hu : α ≤ 1.25)
    (hp : 0 < p) (hq : q ≤ 21/4) (hpD : 19*p ≤ D) (hD : D ≤ 21/4) :
    α*(exp p-1)^2*exp q < 4*(1+D) := by
  have h0 : 0 < D := by linarith only [hpD,hp]
  have hx : exp p-1 ≤ 0.0611*D := by
    refine (inter11_exp_upper hp.le (by linarith only [hpD,hD])).trans ?_
    rw [div_le_iff₀ (by linarith only [hpD,hD])]
    linarith only [hpD,h0,mul_le_mul_of_nonneg_right hD hp.le,hp]
  have hy := pow_le_pow_left₀ (sub_nonneg.mpr (one_le_exp_iff.mpr hp.le)) hx 2
  have hz := mul_le_mul (mul_le_mul hu hy (sq_nonneg _) (by norm_num))
    ((exp_le_exp.mpr hq).trans anchor11_exp192.le) (exp_pos _).le (by positivity)
  linarith only [hz,hD,mul_le_mul_of_nonneg_left hD h0.le]

theorem anchor11_angle_bound (ha : 1 < α) (hu : α ≤ 1.25)
    (hp : 0 < p) (hq : 0 < q) (hql : q ≤ 21/4)
    (hx : 19*(exp ((α-1)*p)-1) ≤ 1-exp (-((α-1)*q))) :
    α*(exp p-1)^2*exp q < 4*(1+chordS (α-1) q) := by
  have hb := sub_pos.mpr ha
  apply anchor11_angle_poly hu hp hql
  · rw [chordS,le_div_iff₀ hb]
    linarith only [hx,add_one_le_exp ((α-1)*p)]
  linarith only [chordS_bound hb hq,hql,mul_nonneg hb.le (sq_nonneg (chordS (α-1) q))]

theorem anchor11_angle_power (ha : 1 < α) (hu : α ≤ 1.25) (hc : 0 < c)
    (hcb : c < b) (hba : b < a) (hs : a+b+c=1)
    (hg : α*(a-b)^2 < 4*(1+chordS (α-1) (log (b/c)))*b*c) :
    a^α+b^α+c^α < 2*(1/2:ℝ)^α := by
  have hb := hc.trans hcb
  have hβ := sub_pos.mpr ha
  have hj := anchor11_jensen ha (by linarith only [hu]) hb hba.le
  have hr := anchor11_half ha hb hc hba.le hs
  have hcc : c^α = b^(α-1)*c*(1-(α-1)*chordS (α-1) (log (b/c))) := by
    rw [chordS,mul_div_cancel₀ _ hβ.ne',sub_sub_cancel,
      rpow_def_of_pos hc,rpow_def_of_pos hb,log_div hb.ne' hc.ne',
      ← exp_log hc,log_exp,← exp_add,←exp_add]
    congr 1
    ring
  have hx := mul_lt_mul_of_pos_left hg (mul_pos hβ (rpow_pos_of_pos hb (α-1-1)))
  have hk : b^(α-1-1) * b = b^(α-1) := by
    rw [rpow_sub hb,rpow_one,div_mul_cancel₀ _ hb.ne']
  rw [←hk] at hcc hr
  linarith only [hj,hr,hcc,hx]

theorem anchor11_angle (ha : 1 < α) (hu : α ≤ 1.25) (hc : 0 < c)
    (hcb : c < b) (hba : b < a) (hs : a+b+c=1)
    (hq : log (b/c) ≤ 21/4) (ht : 2*(1/2:ℝ)^α ≤ a^α+b^α+c^α) :
    1/20 < orbit11Fraction 1 α a b c := by
  have hb := hc.trans hcb
  have ha' := hb.trans hba
  have hβ := sub_pos.mpr ha
  have hp := log_pos ((one_lt_div hb).mpr hba)
  have hq' := log_pos ((one_lt_div hc).mpr hcb)
  have hxy : b^(α-1)*exp ((α-1)*log (a/b)) = a^(α-1) := by
    rw [rpow_def_of_pos hb,log_div ha'.ne' hb.ne',←exp_add,rpow_def_of_pos ha']
    congr 1
    ring
  have hyz : b^(α-1)*exp (-((α-1)*log (b/c))) = c^(α-1) := by
    rw [rpow_def_of_pos hb,log_div hb.ne' hc.ne',←exp_add,rpow_def_of_pos hc]
    congr 1
    ring
  rw [orbit11Fraction,if_neg (by decide : (1:ℕ) ≠ 0),
    lt_div_iff₀ (sub_pos.mpr (rpow_lt_rpow hc.le (hcb.trans hba) hβ))]
  by_contra! hh
  have hx : 19*(exp ((α-1)*log (a/b))-1) ≤ 1-exp (-((α-1)*log (b/c))) := by
    apply le_of_mul_le_mul_left _ (rpow_pos_of_pos hb (α-1))
    linarith only [hh,hxy,hyz]
  have hg := anchor11_angle_bound ha hu hp hq' hq hx
  rw [exp_log (div_pos ha' hb),exp_log (div_pos hb hc)] at hg
  apply not_lt.mpr ht
  apply anchor11_angle_power ha hu hc hcb hba hs
  rw [div_sub_one hb.ne',div_pow,←mul_div_assoc α ((a-b)^2),div_mul_div_comm,
    div_lt_iff₀ (mul_pos (pow_pos hb _) hc)] at hg
  apply lt_of_mul_lt_mul_right _ hb.le
  linarith only [hg]

end Selection
