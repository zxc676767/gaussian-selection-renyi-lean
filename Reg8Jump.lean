import Reg8Arc

/-! A terminal interval of prescribed (scaled) length gives a strict
endpoint deficit even when the whole right-hand interval is large. -/
noncomputable section
open Real Set
namespace Selection
variable {n : ℕ} {u c : Fin n → ℝ} {α h β x y q V S r : ℝ}

theorem reg8_jump_growth (_hb : 0 < β) (hb0 : β ≤ 0.000000000001)
    (hq : 0 < q) (hz : 0.005 ≤ β*q) (hr : 0 ≤ r) (hr' : r ≤ 400*(β*q)) :
    (1+r)^2 < 0.0001*exp ((1-β)*q) := by
  have he : 0.5*q ≤ (1-β)*q := by
    linarith only [mul_le_mul_of_nonneg_right hb0 hq.le,hq]
  have hq1 : 10000000 ≤ q := by
    linarith only [mul_le_mul_of_nonneg_right hb0 hq.le,hz]
  have hq2 : 1+r ≤ 2*q := by
    linarith only [hr',hq1,mul_le_mul_of_nonneg_right hb0 hq.le]
  have hpow := pow_le_pow_left₀ (show 0 ≤ 1+r by positivity) hq2 2
  linarith only [hpow,mul_le_mul_of_nonneg_right hq1 (sq_nonneg q),
    edge_exp_three (show 0 < 0.5*q by positivity),exp_le_exp.mpr he,hq,sq_nonneg q]

theorem reg8_jump_segment (hu : Law u) (c : Fin n → ℝ)
    (hb : 0 < β) (_hx : 0 < x) (_hy : 0 < y)
    (hbar : 1.07 < β*(gaussianM u c (x+y))^2)
    (hzy : 0.005 ≤ β*y*gaussianM u c (x+y)) :
    ∃ s ∈ Ioo 0 y,
      1.0001*β*s*gaussianM u c (x+y) ≤ exp (β*(logGap (gaussianJ u c) (x+y)-
        logGap (gaussianJ u c) (x+y-s)))-1 := by
  let V := gaussianM u c (x+y)
  have hV : 0 < V := gaussianM_pos hu c _
  let s := 0.004/(β*V)
  have hs : 0 < s := by unfold s;positivity
  have he : β*s*V = 0.004 := by
    unfold s
    field_simp
    ring
  have hsy : s < y := by
    apply lt_of_mul_lt_mul_right _ (mul_pos hb hV).le
    change 0.005 ≤ β*y*V at hzy
    linarith only [he,hzy]
  refine ⟨s,⟨hs,hsy⟩,?_⟩
  have h2 : β*s^2 ≤ 0.000015 := by
    change 1.07 < β*V^2 at hbar
    linarith only [mul_lt_mul_of_pos_right hbar (show 0 < β*s^2 by positivity),
      congrArg (fun z => z^2) he]
  let a := β*(logGap (gaussianJ u c) (x+y)-logGap (gaussianJ u c) (x+y-s))
  have ha : 0.0039925 ≤ a := by
    unfold a
    unfold V at he
    linarith only [mul_le_mul_of_nonneg_left (reg8_last_slope hu c hs (x+y)) hb.le,he,h2]
  change 1.0001*β*s*V ≤ exp a-1
  linarith only [he,exp_le_exp.mpr ha,edge_exp_three (show (0:ℝ) < 0.0039925 by norm_num)]

theorem PriceSolution.reg8_jump (hs : PriceSolution α h u c) (ha : 1 < α)
    (hr : NearExtremaRange α (positiveSupport u).card)
    (hx : 0 < x) (hy : 0 < y)
    (he : gapSecant (logGap (gaussianJ u c)) (α-1) x =
      gapSecant (logGap (gaussianJ u c)) (α-1) (x+y))
    (hq : logGap (gaussianJ u c) (x+y)-logGap (gaussianJ u c) x = q)
    (hbar : 1.07 < (α-1)*(gaussianM u c (x+y))^2)
    (hzy : 0.005 ≤ (α-1)*y*gaussianM u c (x+y)) :
    0.0001*((α-1)*y*gaussianM u c (x+y)) ≤
      exp ((α-1)*q)-1-(α-1)*y*gaussianM u c (x+y) := by
  have hb := sub_pos.mpr ha
  obtain ⟨s,hsi,hseg⟩ := reg8_jump_segment hs.law c hb hx hy hbar hzy
  have hlt := lt_add_of_pos_right x hy
  have hArc := reg8_arc (gaussianLogGap_deriv hs.law c)
    (fun t => ((gaussianM_smooth hs.law c).1 t).hasDerivAt)
    (hs.near_critical ha hr) hb hx hlt he
    (show x+y-s ∈ Icc x (x+y) by constructor <;> linarith only [hsi.1,hsi.2])
  have he' := reg8_last_compare (hx.trans hlt) (show s < x+y by linarith only [hx,hsi.2]) hy
    hArc (by rw [add_sub_cancel_right,he]) (by linarith only [hx])
  rw [add_sub_cancel_right,hq] at he'
  apply le_of_mul_le_mul_left _ hsi.1
  linarith only [he',mul_le_mul_of_nonneg_left hseg hy.le]

theorem reg8_jump_cost (hb : 0 < β) (hb0 : β ≤ 0.000000000001)
    (hq : 0 < q) (hcut : 0.005 ≤ β*q)
    (hS : 0 < S) (hV : 0 < V) (hy : 0 < y)
    (hr : 0 ≤ r) (hr' : r ≤ 400*(β*q))
    (ha : 0.0001*(β*y*V) ≤ exp (β*q)-1-β*y*V)
    (ht : exp ((1-β)*q)*S*(exp (β*q)-1-β*y*V) ≤
      V*(1+r)^2*(β*y*S-1+exp (-(β*q)))) : False := by
  have he := reg8_jump_growth hb hb0 hq hcut hr hr'
  have hd : β*y*S-1+exp (-(β*q)) ≤ β*y*S := by
    linarith only [exp_le_exp.mpr (neg_nonpos.mpr (mul_pos hb hq).le),exp_zero]
  linarith only [ht,mul_le_mul_of_nonneg_left ha (mul_pos (exp_pos ((1-β)*q)) hS).le,
    mul_le_mul_of_nonneg_left hd (mul_nonneg hV.le (sq_nonneg (1+r))),
    mul_lt_mul_of_pos_right he (show 0 < β*y*V*S by positivity)]

end Selection

