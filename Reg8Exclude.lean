import Reg8Cancel
import Reg8Large
import Reg8Contact

/-! A stationary triple with a very small upper log gap violates
the second-variation inequality independently of the middle multiplicity. -/
noncomputable section
open Real Set
namespace Selection
variable {n : ℕ} {u c : Fin n → ℝ} {α h p q x y Λ b m : ℝ}

set_option maxHeartbeats 800000 in
theorem PriceSolution.reg8_tail (hs : PriceSolution α h u c)
    (ha : 1 < α) (hβ : α-1 ≤ 0.004)
    (hl : logGap (gaussianJ u c) x = p)
    (hx : 0 < x) (hy : 0 < y) (hb : 0 < b) (hΛ : 0 < Λ)
    (hp : 9/8*x ≤ p) (hU : gaussianM u c 0*x ≤ p)
    (hm : 1 ≤ m) (hJ : gaussianJ u c (-x) = b)
    (hc : 0.1 < (α-1)*((gaussianM u c 0)^2+2*p+2*q))
    (hu : (α-1)*(gaussianM u c 0)^2 ≤ 0.004)
    (hD : 1 < Λ*gaussianM u c x)
    (hyq : y^2 ≤ 4*q) (hvq : y*gaussianM u c (x+y) ≤ 3*q)
    (he : (α-1)*y = Λ*(1-exp (-((α-1)*q))))
    (he' : (α-1)*x = Λ*(exp ((α-1)*p)-1))
    (hlog : (α-1)*log (2*((positiveSupport u).card:ℝ)) ≤ 0.004)
    (hmax : 1 ≤ ((positiveSupport u).card:ℝ)*(b*exp p))
    (ht : let S := gaussianM u c x
          let V := gaussianM u c (x+y)
          let U := gaussianM u c 0
          let β := α-1
          exp ((1-β)*q)*(S*exp (β*q)/V-Λ*S) +
            (y/x)^2*exp (-((1-β)*p))*(S*exp (β*(-p))/U-Λ*S) ≤
              (1+y/x)^2*(Λ*S-1)/m) :
    0.003 < (α-1)*p := by
  by_contra! hup
  let S := gaussianM u c x
  have hβ0 := sub_pos.mpr ha
  have hS := gaussianM_pos hs.law c x
  have hsmall : (α-1)*S^2 ≤ 0.01 := by
    have hw := profile_square_growth hs.law hx hy (fun s _ => gaussianM_deriv_lt_one hs.law c s)
    rw [hl] at hw
    unfold S
    linarith only [hu,hup,mul_lt_mul_of_pos_left hw hβ0]
  have hz0 : 0.045 ≤ (α-1)*q := by linarith only [hc,hu,hup]
  have hz := reg8_scale hβ0 hsmall hz0 hyq hD.le he
  have hn : (1:ℝ) ≤ (positiveSupport u).card := by
    exact_mod_cast (show 1 ≤ (positiveSupport u).card from support_pos hs.law)
  have hm' := reg8_small_inverse hb hn hβ0 hlog hup hz hmax
  have hq0 := pos_of_mul_pos_right (lt_trans (by norm_num : (0:ℝ) < 3) hz) hβ0.le
  have hq : 32 ≤ q := by linarith only [hz,mul_le_mul_of_nonneg_right hβ hq0.le]
  have hsq : S ≤ q := by
    by_contra! hb'
    have he1 := mul_lt_mul_of_pos_left (pow_lt_pow_left₀ hb' hq0.le (by decide : 2 ≠ 0)) hβ0
    linarith only [he1,hsmall,mul_lt_mul_of_pos_right hz hq0,hq]
  have hcost := reg8_cost hβ0 hz.le hy hS (gaussianM_pos hs.law c (x+y)) hΛ hD.le he hvq
  have hsm := reg8_smooth hs.law hb hJ
  obtain ⟨hpu,hps,hsx,htrap⟩ := edge_trap hs.law hx hl hsm
  have hd' : Λ*S*(exp ((α-1)*p)-1) = (α-1)*x*S := by rw [he']; ring
  have hbound := reg8_cancel hβ0 (by linarith only [hβ]) hx hy (gaussianM_pos hs.law c 0)
    ((gaussianM_increasing hs.law c) hx).le hm hD.le
    (show 0 ≤ 1/b + 3*gaussianM u c x by positivity)
    hp hU hpu hps hsx htrap hd' rfl ht
  have hx' : x ≤ 2*S := by unfold S; linarith only [hs.half_gap x]
  have hcontra := reg8_growth (show (0.1:ℝ) ≥ α-1 by linarith only [hβ]) hq hsq hx' hyq hm'
  exact (not_le.mpr hcontra (hcost.trans hbound))

end Selection

