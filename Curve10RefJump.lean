import Curve9Growth
import Short9Floor

noncomputable section
open Real Set
namespace Selection
variable {n : ℕ} {u c : Fin n → ℝ} {α h T η p q x y β V S : ℝ} {i j k : Fin n}

theorem PriceSolution.curve10_ref_middle (hs : PriceSolution α h u c)
    (ha : 1 < α) (hr : α-1 ≤ 1/37)
    (hf : AffinePricing (gaussianJ u c) u c (α-1) T η)
    (hj : 0 < u j) (hjk : u j < u k) (hki : u k < u i) :
    1 < T*(α-1)*(u k)^(α-1)*gaussianM u c (-c k) := by
  have hk := hj.trans hjk
  have hi := hk.trans hki
  have hkp := hki.trans_le (hf.stationary i hi).2.1
  have he := (hs.short9_pair ha (Or.inl (by linarith only [hr])) hf hj hjk hkp).2.1
  rw [hs.near_ratio_eq hf hk,rpow_sub_one hk.ne'] at he
  rw [gaussianM,neg_neg,← hs.mass k hk]
  convert he using 1
  ring

theorem PriceSolution.curve10_ref_top (hs : PriceSolution α h u c)
    (ha : 1 < α) (hr : α-1 ≤ 1/37)
    (hf : AffinePricing (gaussianJ u c) u c (α-1) T η)
    (hj : 0 < u j) (hjk : u j < u k) (hki : u k < u i)
    (ht : c i = 0) (hp : u i = u k * exp p) :
    T*(α-1)*(u k)^(α-1)*exp ((α-1)*p)*gaussianM u c 0 ≤ 1 := by
  have hk := hj.trans hjk
  have hi := hk.trans hki
  have hkp := hki.trans_le (hf.stationary i hi).2.1
  have he := (hs.short9_pair ha (Or.inl (by linarith only [hr])) hf hj hjk hkp).2.2
  have htop : gaussianJ u c 0 = u i := by rw [hs.mass i hi,ht]
  rw [htop,hs.near_ratio_eq hf hi,rpow_sub_one hi.ne',ht] at he
  have hpow : (u i)^(α-1) = (u k)^(α-1)*exp ((α-1)*p) := by
    rw [hp,endpoint_power hk]
  rw [gaussianM,neg_zero,htop]
  rw [hpow] at he
  convert he.le using 1
  ring

theorem curve10_ref_jump_segment (hu : Law u) (c : Fin n → ℝ)
    (hb : 0 < β) (_hx : 0 < x) (_hy : 0 < y)
    (hbar : 1.11 < β*(gaussianM u c (x+y))^2)
    (hzy : 0.06 ≤ β*y*gaussianM u c (x+y)) :
    ∃ s ∈ Ioo 0 y,
      1.0019*β*s*gaussianM u c (x+y) ≤ exp (β*(logGap (gaussianJ u c) (x+y)-
        logGap (gaussianJ u c) (x+y-s)))-1 := by
  let V := gaussianM u c (x+y)
  have hV : 0 < V := gaussianM_pos hu c _
  let s := 0.059/(β*V)
  have hs : 0 < s := by unfold s;positivity
  have he : β*s*V = 0.059 := by
    unfold s
    field_simp
    ring
  have hsy : s < y := by
    apply lt_of_mul_lt_mul_right _ (mul_pos hb hV).le
    change 0.06 ≤ β*y*V at hzy
    linarith only [he,hzy]
  refine ⟨s,⟨hs,hsy⟩,?_⟩
  have h2 : β*s^2 ≤ 0.003137 := by
    change 1.11 < β*V^2 at hbar
    linarith only [mul_lt_mul_of_pos_right hbar (show 0 < β*s^2 by positivity),
      congrArg (fun z => z^2) he]
  let a := β*(logGap (gaussianJ u c) (x+y)-logGap (gaussianJ u c) (x+y-s))
  have ha : 0.0574315 ≤ a := by
    unfold a
    unfold V at he
    linarith only [mul_le_mul_of_nonneg_left (reg8_last_slope hu c hs (x+y)) hb.le,he,h2]
  change 1.0019*β*s*V ≤ exp a-1
  linarith only [he,exp_le_exp.mpr ha,edge_exp_three (show (0:ℝ) < 0.0574315 by norm_num)]

theorem PriceSolution.curve10_ref_jump (hs : PriceSolution α h u c) (ha : 1 < α)
    (hr : α-1 ≤ 1/37)
    (hx : 0 < x) (hy : 0 < y)
    (he : gapSecant (logGap (gaussianJ u c)) (α-1) x =
      gapSecant (logGap (gaussianJ u c)) (α-1) (x+y))
    (hq : logGap (gaussianJ u c) (x+y)-logGap (gaussianJ u c) x = q)
    (hbar : 1.11 < (α-1)*(gaussianM u c (x+y))^2)
    (hzy : 0.06 ≤ (α-1)*y*gaussianM u c (x+y)) :
    0.0019*((α-1)*y*gaussianM u c (x+y)) ≤
      exp ((α-1)*q)-1-(α-1)*y*gaussianM u c (x+y) := by
  have hb := sub_pos.mpr ha
  obtain ⟨s,hsi,hseg⟩ := curve10_ref_jump_segment hs.law c hb hx hy hbar hzy
  have hlt := lt_add_of_pos_right x hy
  have hArc := reg8_arc (gaussianLogGap_deriv hs.law c)
    (fun t => ((gaussianM_smooth hs.law c).1 t).hasDerivAt)
    (hs.short9_amp_critical ha (Or.inl (by linarith only [hr]))) hb hx hlt he
    (show x+y-s ∈ Icc x (x+y) by constructor <;> linarith only [hsi.1,hsi.2])
  have he' := reg8_last_compare (hx.trans hlt) (show s < x+y by linarith only [hx,hsi.2]) hy
    hArc (by rw [add_sub_cancel_right,he]) (by linarith only [hx])
  rw [add_sub_cancel_right,hq] at he'
  apply le_of_mul_le_mul_left _ hsi.1
  linarith only [he',mul_le_mul_of_nonneg_left hseg hy.le]

theorem curve10_ref_exp (hb : β ≤ 1/37) (hq : 20 ≤ q) :
    200000*q^2 ≤ exp ((1-β)*q) := by
  have hq0 : 0 < q := by linarith
  have hs : q/10 ≤ exp (q/20) := by
    linarith only [(profile_tiny_exp (show 0 < q/20 by positivity)).1,
      sq_nonneg (q/20-1)]
  have he : (20000000:ℝ) ≤ exp 17 := by
    have ht := pow_le_pow_left₀ (by norm_num : (0:ℝ) ≤ 2.7)
      (show 2.7 ≤ exp 1 by linarith [exp_one_gt_d9]) 17
    rw [← exp_nat_mul] at ht
    norm_num at ht
    linarith only [ht]
  have h := mul_le_mul he (mul_le_mul hs hs (by positivity) (exp_pos _).le)
    (by positivity) (exp_pos _).le
  rw [← exp_add,← exp_add] at h
  have hl := h.trans (exp_le_exp.mpr (show 17 + (q/20 + q/20) ≤ (1-β)*q by
    linarith only [hq,mul_le_mul_of_nonneg_right hb hq0.le]))
  linarith only [hl]

theorem curve10_ref_growth (hb : 0 < β) (hb' : β ≤ 1/37)
    (hq : 0.005 ≤ β*q) (hq1 : 20 ≤ q)
    (hS : β*S^2 ≤ 3) (hx : x ≤ 2*S) (hy : y^2 ≤ 4*q) :
    4/9*(x+2*y)+(4*(29/6)/27+1/8+4*S/9)*y^2 <
      1/10001*exp ((1-β)*q) := by
  have hq0 : 0 < q := pos_of_mul_pos_right (lt_of_lt_of_le (by norm_num) hq) hb.le
  have hsq : S^2 ≤ 600*q := by
    apply le_of_mul_le_mul_left _ hb
    linarith only [hS,hq]
  have hs : S ≤ 6*q := by
    linarith only [hsq,hq1,sq_nonneg (S-110)]
  have hy' : y ≤ q := by
    linarith only [hy,sq_nonneg (y-3),hq1]
  have hh : 4*(29/6)/27+1/8+4*S/9 ≤ 3*q := by linarith only [hs,hq1]
  have hh' := mul_le_mul hh hy (sq_nonneg _) (show 0 ≤ 3*q by positivity)
  linarith only [curve10_ref_exp hb' hq1,hh',hs,hx,hy',hq1,mul_le_mul_of_nonneg_right hq1 hq0.le]


end Selection

