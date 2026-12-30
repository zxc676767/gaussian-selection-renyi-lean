import ProfileTinyExclusion
import TriadFinal

noncomputable section
open Real Set
namespace Selection
variable {n : ℕ} {u c : Fin n → ℝ} {α h : ℝ} {j : Fin n} {p q x y : ℝ}

theorem PriceSolution.profile_single_geometry (hs : PriceSolution α h u c)
    (hj : 0 < u j) (hn : (positiveSupport u).card = 3)
    (hx : 0 < x) (hy : 0 < y) (hc : c j = -(x+y))
    (hM : 5 ≤ gaussianM u c (x+y)) (hq : q ≤ 1)
    (hl : logGap (gaussianJ u c) x = p)
    (hr : logGap (gaussianJ u c) (x+y) - logGap (gaussianJ u c) x = q) :
    5 ≤ x ∧ y ≤ 0.21 ∧ x^2/4 ≤ p ∧
    x*gaussianM u c (x+y) - 2*x*y/3 - x^2/3 ≤ p ∧ q ≤ y*gaussianM u c (x+y) := by
  obtain ⟨_,_,_,hv⟩ := hs.price
  have h0 := triad_score_cap hs.law hn (v := c) (fun i hi => (hv i hi).1)
  have hgap := (triad_geometry hs.law hn hj hx hy hc h0 hM hr (by linarith)).1
  have hye := (profile_tiny_geometry hs.law hx hy hq hM hr).1
  have hzero := logGap_zero _ (gaussianJ_pos hs.law c 0)
  refine ⟨by linarith,by linarith,?_,?_,?_⟩
  ·
    let k := logGap (gaussianJ u c)
    have hd (t : ℝ) : HasDerivAt (fun z => k z-z^2/4) (gaussianM u c t-t/2) t := by
      convert (gaussianLogGap_deriv hs.law c t).sub (((hasDerivAt_id' t).pow 2).div_const 4) using 1
      norm_num
      ring
    have hm := monotone_of_deriv_nonneg (f := fun z => k z-z^2/4)
      (fun t => (hd t).differentiableAt) (fun t => by
        rw [(hd t).deriv];exact sub_nonneg.mpr (hs.half_gap t))
    have hg : k 0-0^2/4 ≤ k x-x^2/4 := hm hx.le
    unfold k at hg
    linarith only [hg,hl,hzero]
  ·
    let M := gaussianM u c
    let K := logGap (gaussianJ u c)
    have hd (u : ℝ) : HasDerivAt (fun t => M t - 2*t/3) (deriv M u - 2/3) u := by
      simpa only [mul_one] using
        (((gaussianM_smooth hs.law c).1 u).hasDerivAt.sub
          (((hasDerivAt_id' u).const_mul 2).div_const 3))
    have hdecr : AntitoneOn (fun t => M t - 2*t/3) (Iic (x+y)) := by
      apply antitoneOn_of_deriv_nonpos (convex_Iic _)
        (fun t _ => (hd t).continuousAt.continuousWithinAt)
        (fun t _ => (hd t).differentiableAt.differentiableWithinAt)
      intro t ht
      rw [(hd t).deriv]
      have ht' : t ≤ x+y := mem_Iic.mp (interior_subset ht)
      have h := (gaussianM_fisher hs.law (by omega) hj (show c j ≤ -t by linarith)).2
      rw [neg_neg,hn] at h
      norm_num at h
      unfold M
      linarith
    have hD (t : ℝ) : HasDerivAt (fun s => K s - s^2/3) (M t - 2*t/3) t := by
      convert (gaussianLogGap_deriv hs.law c t).sub (((hasDerivAt_id' t).pow 2).div_const 3) using 1
      norm_num [M]
    obtain ⟨z,hz,he⟩ := exists_hasDerivAt_eq_slope (fun s => K s - s^2/3)
      (fun t => M t - 2*t/3) hx (fun t _ => (hD t).continuousAt.continuousWithinAt)
      (fun t _ => hD t)
    have hzx : z ≤ x+y := by linarith [hz.2]
    have hw := (le_div_iff₀ (sub_pos.mpr hx)).mp
      ((hdecr (mem_Iic.mpr hzx) right_mem_Iic hzx).trans_eq he)
    unfold K M at hw
    linarith only [hw,hzero,hl]
  have hxy := lt_add_of_pos_right x hy
  obtain ⟨z,hz,he⟩ := exists_hasDerivAt_eq_slope (logGap (gaussianJ u c)) (gaussianM u c) hxy
    (fun t _ => (gaussianLogGap_deriv hs.law c t).continuousAt.continuousWithinAt)
    (fun t _ => gaussianLogGap_deriv hs.law c t)
  have hw := (div_le_iff₀ (sub_pos.mpr hxy)).mp
    (he.symm.trans_le (gaussianM_increasing hs.law c hz.2).le)
  linarith only [hw,hr]

end Selection
