import Reg8Gate

/-! Two quantitative restrictions on a stationary three-level law.
No second variation is used here. -/
noncomputable section
open Real Set
namespace Selection
variable {n : ℕ} {u c : Fin n → ℝ} {α h T η p x y : ℝ} {i j k : Fin n}

theorem PriceSolution.reg8_top (hs : PriceSolution α h u c)
    (ha : 1 < α) (hr : NearExtremaRange α (positiveSupport u).card)
    (hf : AffinePricing (gaussianJ u c) u c (α-1) T η)
    (hj : 0 < u j) (hjk : u j < u k) (hki : u k < u i)
    (ht : c i = 0) (hp : u i = u k * exp p) :
    T*(α-1)*(u k)^(α-1)*exp ((α-1)*p)*gaussianM u c 0 ≤ 1 := by
  have hk := hj.trans hjk
  have hi := hk.trans hki
  have hkp := hki.trans_le (hf.stationary i hi).2.1
  have he := (hs.near_pair ha hr hf hj hjk hkp).2.2
  have htop : gaussianJ u c 0 = u i := by rw [hs.mass i hi,ht]
  rw [htop,hs.near_ratio_eq hf hi,rpow_sub_one hi.ne',ht] at he
  have hpow : (u i)^(α-1) = (u k)^(α-1)*exp ((α-1)*p) := by
    rw [hp,endpoint_power hk]
  rw [gaussianM,neg_zero,htop]
  rw [hpow] at he
  convert he.le using 1
  ring

theorem PriceSolution.reg8_tie (hs : PriceSolution α h u c)
    (ha : 1 < α) (hr : NearExtremaRange α (positiveSupport u).card)
    (hb0 : α-1 ≤ 0.000000000001) (hu : (α-1)*(gaussianM u c 0)^2 ≤ 0.000000000001)
    (hf : AffinePricing (gaussianJ u c) u c (α-1) T η)
    (hj : 0 < u j) (hjk : u j < u k) (hki : u k < u i)
    (hx : 0 < x) (hy : 0 < y) (hkx : c k = -x) (hjy : c j = -(x+y)) :
    gapSecant (logGap (gaussianJ u c)) (α-1) x =
      gapSecant (logGap (gaussianJ u c)) (α-1) (x+y) ∧
      1.07 < (α-1)*(gaussianM u c (x+y))^2 := by
  have hk := hj.trans hjk
  have hi := hk.trans hki
  have hkp := hki.trans_le (hf.stationary i hi).2.1
  have he := ((hf.stationary k hk).secant hf.order hf.mult hkp).trans
    ((hf.stationary j hj).secant hf.order hf.mult (hjk.trans hkp)).symm
  rw [hf.price_diff hk,hf.price_diff hj,hkx,hjy,neg_neg,neg_neg] at he
  obtain ⟨t,ht,hz⟩ := localCut_zero (fun t _ => gaussianLogGap_deriv hs.law c t)
    hx (lt_add_of_pos_right x hy) he
  have ht' := hs.reg8_gate ha hr hb0 hu (hx.trans ht.1) hz
  refine ⟨he,ht'.trans_le ?_⟩
  exact mul_le_mul_of_nonneg_left (pow_le_pow_left₀ (gaussianM_pos hs.law c _).le
    ((gaussianM_increasing hs.law c) ht.2).le 2) (sub_pos.mpr ha).le

end Selection
