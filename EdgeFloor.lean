import EdgeActual

/-! A lower bound on a logarithmic gap from an initial constant lower
bound and the affine minorant tangent to the terminal unit slope. -/
noncomputable section
open Real Set
namespace Selection

theorem edge_floor_split {n : ℕ} {u c : Fin n → ℝ} {x y q a : ℝ} (hu : Law u)
    (he : logGap (gaussianJ u c) (x+y) - logGap (gaussianJ u c) x = q)
    (ha : 0 < a) (ha' : a ≤ y) :
    (y-a)*gaussianM u c x + a*gaussianM u c (x+y) - a^2/2 ≤ q := by
  let F := logGap (gaussianJ u c)
  let M := gaussianM u c
  let b := x+y-a
  have hd : ∀ t, HasDerivAt F (M t) t := gaussianLogGap_deriv hu c
  have hxb : x ≤ b := by unfold b;linarith only [ha']
  have hb : b < x+y := sub_lt_self _ ha
  have hh : (y-a)*M x ≤ F b-F x := by
    rcases hxb.eq_or_lt with h|h
    · rw [← h,sub_self,show y-a = 0 by unfold b at h;linarith only [h],zero_mul]
    obtain ⟨t,ht,hg⟩ := exists_hasDerivAt_eq_slope F M h
      (fun t _ => (hd t).continuousAt.continuousWithinAt) (fun t _ => hd t)
    have hmt : M x ≤ M t := (gaussianM_increasing hu c).monotone ht.1.le
    have hl := (le_div_iff₀ (sub_pos.mpr h)).mp (hmt.trans_eq hg)
    rw [show b-x = y-a by unfold b;ring] at hl
    exact (mul_comm _ _).trans_le hl
  have hd' (s : ℝ) : HasDerivAt (fun t => F t-t^2/2) (M s-s) s := by
    convert (hd s).sub (((hasDerivAt_id' s).pow 2).div_const 2) using 1
    ring
  obtain ⟨t,ht,hg⟩ := exists_hasDerivAt_eq_slope
    (fun s => F s-s^2/2) (fun s => M s-s) hb
    (fun s _ => (hd' s).continuousAt.continuousWithinAt) (fun s _ => hd' s)
  have hmt : M (x+y)-(x+y) ≤ M t-t := (gaussianM_difference hu c).antitone ht.2.le
  have hl := (le_div_iff₀ (sub_pos.mpr hb)).mp (hmt.trans_eq hg)
  change F (x+y) - F x = q at he
  change (y-a)*M x + a*M (x+y) - a^2/2 ≤ q
  unfold b at hh hl
  linarith only [hh,hl,he]

theorem edge_floor {n : ℕ} {u c : Fin n → ℝ} {x y q : ℝ}
    (hu : Law u) (hy : 0 < y)
    (he : logGap (gaussianJ u c) (x+y) - logGap (gaussianJ u c) x = q)
    (hs : 9/8 ≤ gaussianM u c x) (hv : 5 ≤ gaussianM u c (x+y))
    (hy' : y^2 ≤ 4*q) (hq : q ≤ 20) :
    let V := gaussianM u c (x+y)
    y*V ≤ max (q+7.51) (40/9*(q-7.5)) ∧ (3.65 ≤ y → 11.58 ≤ q) := by
  dsimp only
  constructor
  · rcases le_total y (31/8) with h|h
    · apply le_max_of_le_left
      linarith only [edge_floor_split hu he hy le_rfl,pow_le_pow_left₀ hy.le h 2]
    apply le_max_of_le_right
    have hy9 : y ≤ 9 := by nlinarith only [hy',hq]
    have hcoef : 0 ≤ 31/8 - 9/40*y := by linarith only [hy9]
    linarith only [edge_floor_split hu he (by norm_num : (0:ℝ) < 31/8) h,
      mul_le_mul_of_nonneg_left hv hcoef, mul_le_mul_of_nonneg_left hs (sub_nonneg.mpr h)]
  intro h
  have hs0 : 0 ≤ gaussianM u c x := (gaussianM_pos hu c x).le
  linarith only [edge_floor_split hu he (by norm_num : (0:ℝ) < 3.65) h,
    mul_nonneg (sub_nonneg.mpr h) hs0,hv]

end Selection
