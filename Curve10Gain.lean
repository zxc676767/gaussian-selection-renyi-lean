import Curve9Gain
import Curve10Integral

noncomputable section
open Real Set
namespace Selection
variable {β S V x y r q A D : ℝ}

theorem curve10_large_exp (hb : β ≤ 1/100) (hq : 4 ≤ q) (h20 : q ≤ 20) :
    (1+0.22*q)*(6.25*q) < exp ((1-β)*q) := by
  have hp : 0 < q := by linarith only [hq]
  have h1 := pow_le_pow_left₀ (by norm_num : (0:ℝ) ≤ 2.7)
    (show 2.7 ≤ exp 1 by linarith [exp_one_gt_d9]) 3
  rw [← exp_nat_mul] at h1
  norm_num at h1
  have hu : 2.56 ≤ exp 0.96 := by
    linarith only [edge_exp_three (show (0:ℝ) < 0.96 by norm_num)]
  have h3 := mul_le_mul h1 hu (by norm_num) (exp_pos _).le
  rw [← exp_add,show (3:ℝ)+0.96=3.96 by norm_num] at h3
  have h2 : 3.96 ≤ (1-β)*q := by
    linarith only [hq,mul_le_mul_of_nonneg_right hb hp.le]
  have h4 := mul_le_mul (show 50 ≤ exp 3.96 by linarith only [h3])
    (add_one_le_exp ((1-β)*q-3.96)) (by linarith only [h2]) (exp_pos _).le
  rw [← exp_add,show 3.96+((1-β)*q-3.96)=(1-β)*q by ring] at h4
  linarith only [h4,mul_nonneg (sub_nonneg.mpr hq) (sub_nonneg.mpr h20),
    hq,h20,mul_le_mul_of_nonneg_right hb hp.le]

theorem curve10_spread (hb : 0 < β) (hS : 0 < S) (hV : 0 < V)
    (hy : 0 < y) (hSq : y*S ≤ q) (hVq : y*V ≤ 3*q)
    (hcap : y*V ≤ q+y^2/2) (hstep : V-S ≤ y)
    (hh : 1.11 < β*V^2) (hz : β*q ≤ 0.2) :
    0.64 ≤ β*S^2 ∧ (β*q ≤ 0.04 → 1.109-2*(β*q) ≤ β*S^2) := by
  have hd := mul_le_mul_of_nonneg_right hstep (add_pos hV hS).le
  have hw : 0.31 ≤ β*S^2 := by
    have he : V^2-S^2 ≤ 4*q := by linarith only [hd,hSq,hVq]
    linarith only [hh,hz,mul_le_mul_of_nonneg_left he hb.le]
  have hl {a : ℝ} (ha : 0 ≤ a) (hd : β*q ≤ a) :
      β*y^2*(β*S^2) ≤ a^2 := by
    have he := (mul_le_mul_of_nonneg_left hSq hb.le).trans hd
    linarith only [pow_le_pow_left₀ (show 0 ≤ β*(y*S) by positivity) he 2,ha]
  have he : V^2-S^2 ≤ 2*q + y^2/2 := by linarith only [hd,hSq,hcap]
  have ht : 0 ≤ β*y^2 := by positivity
  constructor
  · have hy' : β*y^2 ≤ 0.14 := by
      linarith only [hl (by norm_num) hz,mul_le_mul_of_nonneg_left hw ht]
    linarith only [hh,hz,hy',mul_le_mul_of_nonneg_left he hb.le]
  intro h04
  have hw' : 0.95 ≤ β*S^2 := by
    have h1 : V^2-S^2 ≤ 4*q := by linarith only [hd,hSq,hVq]
    linarith only [hh,h04,mul_le_mul_of_nonneg_left h1 hb.le]
  have hy' : β*y^2 ≤ 0.002 := by
    linarith only [hl (by norm_num) h04,mul_le_mul_of_nonneg_left hw' ht]
  linarith only [hh,hy',mul_le_mul_of_nonneg_left he hb.le]

theorem curve10_weight (hb : 0 < β) (hb0 : β ≤ 1/100)
    (hx : 0 < x) (hy : 0 < y) (hS : 0 < S) (hV : 0 < V)
    (hSq : y*S ≤ q) (hstep : V-S ≤ y) (hs : S-(x+y) ≤ 3)
    (hz : β*q ≤ 0.2) (hw : 0.64 ≤ β*S^2) :
    8 ≤ S ∧ V*(1+y/x)^2 ≤ (1+0.22*q)*S := by
  have hs' : 8 ≤ S := by
    by_contra! he
    have h2 := mul_lt_mul_of_pos_left
      (pow_lt_pow_left₀ he hS.le (show (2:ℕ) ≠ 0 by decide)) hb
    linarith only [hw,h2,hb0]
  refine ⟨hs',?_⟩
  have hq : 0 < q := (mul_pos hy hS).trans_le hSq
  have he : 0.2 ≤ β*(S*x) := by
    have hx' : 0.625*S ≤ x+y := by linarith only [hs',hs]
    linarith only [hw,hz,mul_le_mul_of_nonneg_left hx' (mul_pos hb hS).le,
      mul_le_mul_of_nonneg_left hSq hb.le]
  let r := y/x
  have hr : 0 ≤ r := (div_pos hy hx).le
  have hr' : r ≤ 5*(β*q) := by
    change y/x ≤ 5*(β*q)
    rw [div_le_iff₀ hx]
    apply le_of_mul_le_mul_right _ hS
    linarith only [mul_le_mul_of_nonneg_left hSq (show 0 ≤ β*(S*x) by positivity),
      mul_le_mul_of_nonneg_left he (mul_pos hy hS).le]
  have hyz : y ≤ 1.6*(β*q)*S := by
    apply le_of_mul_le_mul_right _ hS
    linarith only [hSq,mul_le_mul_of_nonneg_left hw hq.le,hq]
  have hv : V ≤ 1.32*S := by
    linarith only [hstep,hyz,hS,mul_le_mul_of_nonneg_right hz hS.le]
  have hr2 : r ≤ 1 := by linarith only [hr',hz]
  have hh : V*(1+r)^2 ≤ (1+22*(β*q))*S := by
    linarith only [hstep,hyz,mul_le_mul_of_nonneg_left hr2 (mul_nonneg hV.le hr),
      mul_le_mul_of_nonneg_right hv hr,mul_le_mul_of_nonneg_right hr' hS.le,
      mul_pos (mul_pos hb hq) hS]
  change V*(1+r)^2 ≤ (1+0.22*q)*S
  linarith only [hh,mul_le_mul_of_nonneg_right hb0 (mul_pos hq hS).le]

theorem curve10_absorb (hb0 : β ≤ 1/100)
    (hq : 0 < q) (hS : 0 < S) (hz : β*q ≤ 0.04)
    (hs : 1.109-2*(β*q) ≤ β*S^2) :
    ∃ c : ℝ, 0 < c ∧ 0.6 ≤ c*((β*S^2-1)*S) ∧
      (1+0.22*q)*(1+c*q) < exp ((1-β)*q) := by
  have he : 1+0.99*q+0.49*q^2+0.16*q^3 ≤ exp ((1-β)*q) := by
    have hw : 0.99*q ≤ (1-β)*q := by
      linarith only [mul_le_mul_of_nonneg_right hb0 hq.le]
    linarith only [edge_exp_three (show 0 < 0.99*q by positivity),
      exp_le_exp.mpr hw,sq_nonneg q,pow_pos hq 3]
  have hcut := mul_le_mul_of_nonneg_right hb0 hq.le
  have hS' : 10 ≤ S := by
    by_contra! hh
    have h₁ := mul_le_mul_of_nonneg_left (pow_le_pow_left₀ hS.le hh.le 2)
      (show (0:ℝ) ≤ 1/100 by norm_num)
    linarith only [h₁,hs,hz,mul_le_mul_of_nonneg_right hb0 (sq_nonneg S)]
  rcases le_total q 1 with h1|h1
  · have hh : 1.089 ≤ β*S^2 := by linarith only [hs,hcut,h1]
    refine ⟨0.7,by norm_num,?_,?_⟩
    · linarith only [hS',mul_le_mul_of_nonneg_right hh hS.le]
    linarith only [he,hq,sq_nonneg q,pow_pos hq 3]
  rcases le_total q 2.5 with h2|h2
  · have hh : 1.059 ≤ β*S^2 := by linarith only [hs,hcut,h2]
    refine ⟨1.05,by norm_num,?_,?_⟩
    · linarith only [hS',mul_le_mul_of_nonneg_right hh hS.le]
    linarith only [he,hq,mul_le_mul_of_nonneg_right h1 hq.le,
      mul_le_mul_of_nonneg_right h1 (sq_nonneg q)]
  have hh : 1.029 ≤ β*S^2 := by linarith only [hs,hz]
  refine ⟨2.1,by norm_num,?_,?_⟩
  · linarith only [hS',mul_le_mul_of_nonneg_right hh hS.le]
  have hv := curve10_quartic (show 0 ≤ 0.99*q by positivity)
  have hw' : 0.99*q ≤ (1-β)*q := by linarith only [hcut]
  linarith only [hv,exp_le_exp.mpr hw',hq,mul_le_mul_of_nonneg_right h2 hq.le,
    mul_le_mul_of_nonneg_right h2 (sq_nonneg q),mul_le_mul_of_nonneg_right h2 (pow_pos hq 3).le]

end Selection
