import Curve10Cost

/-! A sharp spread estimate between the middle and the last prices. -/
noncomputable section
open Real Set
namespace Selection
variable {n : ℕ} {u c : Fin n → ℝ} {β S V x y r q A D : ℝ}

theorem curve10_ref_span (hu : Law u) (hy : 0 < y)
    (hq : logGap (gaussianJ u c) (x+y)-logGap (gaussianJ u c) x = q) :
    (gaussianM u c (x+y))^2-(gaussianM u c x)^2 ≤ 2*q := by
  let M := gaussianM u c
  let K := logGap (gaussianJ u c)
  let G := fun s => (M s)^2 - 2*K s
  have hd (s : ℝ) : HasDerivAt G
      (2*M s*deriv M s - 2*M s) s := by
    simpa only [Nat.cast_ofNat, Nat.reduceSub, pow_one] using
      ((((gaussianM_smooth hu c).1 s).hasDerivAt.pow 2).sub
        ((gaussianLogGap_deriv hu c s).const_mul 2))
  have ha : StrictAnti G := by
    apply strictAnti_of_deriv_neg
    intro t
    have hlt : deriv M t < 1 := gaussianM_deriv_lt_one hu c _
    have hm : 0 < M t := gaussianM_pos hu c _
    rw [(hd t).deriv]
    linarith only [mul_lt_mul_of_pos_left hlt hm]
  have he := ha (lt_add_of_pos_right x hy)
  unfold G M K at he
  linarith only [he,hq]

theorem curve10_ref_weight (hb : 0 < β) (hb0 : β ≤ 1/70)
    (hx : 0 < x) (hy : 0 < y) (hS : 0 < S) (hV : 0 < V)
    (hSq : y*S ≤ q) (hstep : V-S ≤ y) (hs : S-(x+y) ≤ 3)
    (hz : β*q ≤ 0.12) (hw : 0.87 ≤ β*S^2) :
    V*(1+y/x)^2 ≤ (1+0.12*q)*S := by
  have hs' : 7.8 ≤ S := by
    by_contra! he
    have h2 := mul_lt_mul_of_pos_left
      (pow_lt_pow_left₀ he hS.le (show (2:ℕ) ≠ 0 by decide)) hb
    linarith only [hw,h2,hb0]
  have hq : 0 < q := (mul_pos hy hS).trans_le hSq
  have he : 0.4 ≤ β*(S*x) := by
    have hx' : 0.61*S ≤ x+y := by linarith only [hs',hs]
    linarith only [hw,hz,mul_le_mul_of_nonneg_left hx' (mul_pos hb hS).le,
      mul_le_mul_of_nonneg_left hSq hb.le]
  let r := y/x
  have hr : 0 ≤ r := (div_pos hy hx).le
  have hr' : r ≤ 2.5*(β*q) := by
    change y/x ≤ 2.5*(β*q)
    rw [div_le_iff₀ hx]
    apply le_of_mul_le_mul_right _ hS
    linarith only [mul_le_mul_of_nonneg_left hSq (show 0 ≤ β*(S*x) by positivity),
      mul_le_mul_of_nonneg_left he (mul_pos hy hS).le]
  have hyz : y ≤ 1.16*(β*q)*S := by
    apply le_of_mul_le_mul_right _ hS
    linarith only [hSq,mul_le_mul_of_nonneg_left hw hq.le,hq]
  have hv : V ≤ 1.14*S := by
    linarith only [hstep,hyz,hS,mul_le_mul_of_nonneg_right hz hS.le]
  have hr2 : r ≤ 0.3 := by linarith only [hr',hz]
  have hh : V*(1+r)^2 ≤ (1+8*(β*q))*S := by
    linarith only [hstep,hyz,mul_le_mul_of_nonneg_left hr2 (mul_nonneg hV.le hr),
      mul_le_mul_of_nonneg_right hv hr,mul_le_mul_of_nonneg_right hr' hS.le,
      mul_pos (mul_pos hb hq) hS]
  change V*(1+r)^2 ≤ (1+0.12*q)*S
  linarith only [hh,hq,mul_pos hq hS,mul_le_mul_of_nonneg_right hb0 (mul_pos hq hS).le]

theorem curve10_ref_weight_large (hb : 0 < β) (hb0 : β ≤ 1/70)
    (hx : 0 < x) (hy : 0 < y) (hS : 0 < S) (hV : 0 < V)
    (hSq : y*S ≤ q) (hstep : V-S ≤ y) (hs : V-(x+y) ≤ 3)
    (hq : q ≤ 20) (hh : 1.11 < β*V^2) (hw : 0.53 ≤ β*S^2) :
    V*(1+y/x)^2 ≤ 11*S := by
  have hs' : 6 ≤ S := by
    by_contra! he
    have h2 := mul_lt_mul_of_pos_left
      (pow_lt_pow_left₀ he hS.le (show (2:ℕ) ≠ 0 by decide)) hb
    linarith only [hw,h2,hb0]
  have hv' : 8.8 ≤ V := by
    by_contra! he
    have h2 := mul_lt_mul_of_pos_left
      (pow_lt_pow_left₀ he hV.le (show (2:ℕ) ≠ 0 by decide)) hb
    linarith only [hh,h2,hb0]
  have hy' : y ≤ 3.34 := by
    linarith only [mul_le_mul_of_nonneg_left hs' hy.le,hq,hSq]
  have hr : 1+y/x ≤ 2.5 := by
    rw [← le_sub_iff_add_le',div_le_iff₀ hx]
    linarith only [hs,hy',hv']
  have hs2 := pow_le_pow_left₀ (show 0 ≤ 1+y/x by positivity) hr 2
  linarith only [hs',hy',hstep,mul_le_mul_of_nonneg_left hs2 hV.le]

theorem curve10_ref_absorb (hb0 : β ≤ 1/70)
    (hq : 0 < q) (hS : 0 < S) (hz : β*q ≤ 0.06)
    (hs : 1.11-2*(β*q) ≤ β*S^2) :
    ∃ c : ℝ, 0 < c ∧ 0.6 ≤ c*((0.108-β*q)*S) ∧
      (1+0.12*q)*(1+c*q) < exp ((1-β)*q) := by
  have he : 1+0.98*q+0.48*q^2+0.15*q^3 ≤ exp ((1-β)*q) := by
    have hw : 0.98*q ≤ (1-β)*q := by
      linarith only [hq,mul_le_mul_of_nonneg_right hb0 hq.le]
    linarith only [edge_exp_three (show 0 < 0.98*q by positivity),
      exp_le_exp.mpr hw,sq_nonneg q,pow_pos hq 3]
  have hcut := mul_le_mul_of_nonneg_right hb0 hq.le
  have hS' : 8.3 ≤ S := by
    by_contra! hh
    have h₁ := mul_le_mul_of_nonneg_left (pow_le_pow_left₀ hS.le hh.le 2)
      (show (0:ℝ) ≤ 1/70 by norm_num)
    linarith only [h₁,hs,hz,mul_le_mul_of_nonneg_right hb0 (sq_nonneg S)]
  rcases le_total q 1 with h1|h1
  · have hh : β*q ≤ 0.015 := by linarith only [hcut,h1]
    refine ⟨0.8,by norm_num,?_,?_⟩
    · linarith only [hS',mul_le_mul_of_nonneg_right hh hS.le]
    linarith only [he,hq,sq_nonneg q,pow_pos hq 3]
  rcases le_total q 2 with h2|h2
  · have hh : β*q ≤ 0.029 := by linarith only [hcut,h2]
    refine ⟨1,by norm_num,?_,?_⟩
    · linarith only [hS',mul_le_mul_of_nonneg_right hh hS.le]
    linarith only [he,hq,mul_le_mul_of_nonneg_right h1 hq.le,pow_pos hq 3]
  refine ⟨1.52,by norm_num,?_,?_⟩
  · linarith only [hS',mul_le_mul_of_nonneg_right hz hS.le]
  linarith only [he,hq,mul_le_mul_of_nonneg_right h2 hq.le,
    mul_le_mul_of_nonneg_right h2 (sq_nonneg q)]

end Selection
