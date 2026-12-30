import NearExtremaRegular

/-! A forbidden total log separation from the two outer prices. -/
noncomputable section
open Real Set
namespace Selection

variable {n : ℕ} {u c : Fin n → ℝ} {α h T η p q : ℝ} {i j k : Fin n}

theorem PriceSolution.reg8_contact (hs : PriceSolution α h u c)
    (ha : 1 < α) (hr : NearExtremaRange α (positiveSupport u).card)
    (hf : AffinePricing (gaussianJ u c) u c (α-1) T η)
    (hj : 0 < u j) (hjk : u j < u k) (hki : u k < u i)
    (hT : logGap (gaussianJ u c) (-c j) = p+q) :
    0.1 < (α-1)*((gaussianM u c 0)^2+2*p+2*q) := by
  have hk := hj.trans hjk
  have hi := hk.trans hki
  have hkp := hki.trans_le (hf.stationary i hi).2.1
  have hp := priceGap_pos hf.order hf.mult hk hkp
  have hp' := priceGap_strict hf.order hf.mult (gaussianJ u c 0) hj hjk
  have he := ((hf.stationary k hk).secant hf.order hf.mult hkp).trans
    ((hf.stationary j hj).secant hf.order hf.mult (hjk.trans hkp)).symm
  obtain ⟨t,ht,hz⟩ := localCut_zero (fun t _ => gaussianLogGap_deriv hs.law c t) hp hp' he
  have ht0 := hp.trans ht.1
  have htj := ht.2.trans_eq (hf.price_diff hj)
  have hc := (hs.near_curvature ht0.le).trans_lt (hs.near_critical ha hr t ht0 hz)
  have hw := profile_square_growth hs.law ht0 (show (0:ℝ) < 1 by norm_num)
    (fun s _ => gaussianM_deriv_lt_one hs.law c s)
  have hmo : StrictMono (logGap (gaussianJ u c)) := by
    apply strictMono_of_deriv_pos
    intro s
    rw [(gaussianLogGap_deriv hs.law c s).deriv]
    exact gaussianM_pos hs.law c _
  have hg := (hmo htj).trans_eq hT
  linarith only [hc,mul_lt_mul_of_pos_left hw (sub_pos.mpr ha),
    mul_lt_mul_of_pos_left hg (sub_pos.mpr ha)]

theorem PriceSolution.reg8_middle (hs : PriceSolution α h u c)
    (ha : 1 < α) (hr : NearExtremaRange α (positiveSupport u).card)
    (hf : AffinePricing (gaussianJ u c) u c (α-1) T η)
    (hj : 0 < u j) (hjk : u j < u k) (hki : u k < u i) :
    1 < T*(α-1)*(u k)^(α-1)*gaussianM u c (-c k) := by
  have hk := hj.trans hjk
  have hi := hk.trans hki
  have hkp := hki.trans_le (hf.stationary i hi).2.1
  have he := (hs.near_pair ha hr hf hj hjk hkp).2.1
  rw [hs.near_ratio_eq hf hk,rpow_sub_one hk.ne'] at he
  rw [gaussianM,neg_neg,← hs.mass k hk]
  convert he using 1
  ring

theorem reg8_small_inverse {b N β : ℝ} (hb : 0 < b) (hn : 1 ≤ N)
    (hβ : 0 < β) (hs : β*log (2*N) ≤ 0.004) (hp : β*p ≤ 0.003) (hq : 3 < β*q)
    (hmax : 1 ≤ N*(b*exp p)) : 1/b ≤ exp (q/8) := by
  have hn0 := zero_lt_one.trans_le hn
  have hL : log (2*N)+p ≤ q/8 := by
    apply le_of_mul_le_mul_left _ hβ
    linarith only [hs,hp,hq]
  have h := exp_le_exp.mpr hL
  rw [exp_add,exp_log (by positivity)] at h
  rw [div_le_iff₀ hb]
  linarith only [hmax,mul_le_mul_of_nonneg_right h hb.le]

end Selection

