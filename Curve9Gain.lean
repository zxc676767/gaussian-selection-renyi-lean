import Curve9Tiny
import Curve9Spread

/-! Short last gaps are controlled by the trapezoid error in the
Gaussian score. The factor from the mass ratio absorbs this error
in four explicit ranges of log mass ratios. -/
noncomputable section
open Real Set
namespace Selection
variable {β S V x y r q A D : ℝ}

theorem curve9_large_exp (hb : β ≤ 1/250) (hq : 8 ≤ q) (h20 : q ≤ 20) :
    (1+0.04*q)*(1+20*q) < exp ((1-β)*q) := by
  have hp : 0 < q := by linarith only [hq]
  have h1 := pow_le_pow_left₀ (by norm_num : (0:ℝ) ≤ 2.7)
    (show 2.7 ≤ exp 1 by linarith [exp_one_gt_d9]) 7
  rw [← exp_nat_mul] at h1
  norm_num at h1
  have h2 : 7 ≤ (1-β)*q := by
    linarith only [hq,mul_le_mul_of_nonneg_right hb hp.le]
  linarith only [h1,exp_le_exp.mpr h2,h20,mul_le_mul_of_nonneg_right h20 hp.le]

theorem curve9_score_gap (hb : 0 < β)
    (hS : 0 < S) (hV : 0 < V)
    (hSq : y*S ≤ q) (hVq : y*V ≤ 3*q) (hstep : V-S ≤ y)
    (hh : 1.11 < β*V^2) (hz : β*q ≤ 0.08) : 0.79 ≤ β*S^2 := by
  have h1 : V^2-S^2 ≤ 4*q := by
    linarith only [mul_le_mul_of_nonneg_right hstep (add_pos hV hS).le,hSq,hVq]
  linarith only [hh,hz,mul_le_mul_of_nonneg_left h1 hb.le]

theorem curve9_small_ratio (hb : 0 < β) (hb0 : β ≤ 1/250)
    (hx : 0 < x) (hy : 0 < y) (hS : 0 < S)
    (hSq : y*S ≤ q) (hs : S-(x+y) ≤ 5)
    (hz : β*q ≤ 0.08) (hw : 0.79 ≤ β*S^2) : y/x ≤ 3*(β*q) := by
  have hs' : 14 ≤ S := by
    by_contra! he
    have h1 := mul_le_mul_of_nonneg_left (pow_le_pow_left₀ hS.le he.le 2) hb.le
    linarith only [hw,h1,hb0]
  have he : 1/3 ≤ β*(S*x) := by
    have hx' : 0.64*S ≤ x+y := by linarith only [hs',hs]
    linarith only [hw,hz,mul_le_mul_of_nonneg_left hx' (mul_pos hb hS).le,
      mul_le_mul_of_nonneg_left hSq hb.le]
  rw [div_le_iff₀ hx]
  apply le_of_mul_le_mul_right _ hS
  linarith only [mul_le_mul_of_nonneg_left hSq (show 0 ≤ β*(S*x) by positivity),
    mul_le_mul_of_nonneg_left he (mul_pos hy hS).le]

theorem curve9_weight (hb : 0 < β) (hb0 : β ≤ 1/250)
    (hy : 0 < y) (hS : 0 < S) (hV : 0 < V)
    (hSq : y*S ≤ q) (hstep : V-S ≤ y)
    (hz : β*q ≤ 0.08) (hw : 0.79 ≤ β*S^2)
    (hr : 0 ≤ r) (hr' : r ≤ 3*(β*q)) :
    V*(1+r)^2 ≤ (1+0.04*q)*S := by
  have hq : 0 < q := (mul_pos hy hS).trans_le hSq
  have hyz : y ≤ 1.3*(β*q)*S := by
    apply le_of_mul_le_mul_right _ hS
    linarith only [hSq,mul_le_mul_of_nonneg_left hw hq.le,hq]
  have hv : V ≤ 1.12*S := by
    linarith only [hstep,hyz,hS,mul_le_mul_of_nonneg_right hz hS.le]
  have hr2 : r ≤ 0.25 := by linarith only [hr',hz]
  have hh : V*(1+r)^2 ≤ (1+10*(β*q))*S := by
    linarith only [hstep,hyz,mul_le_mul_of_nonneg_left hr2 (mul_nonneg hV.le hr),
      mul_le_mul_of_nonneg_right hv hr,mul_le_mul_of_nonneg_right hr' hS.le,
      mul_pos (mul_pos hb hq) hS]
  linarith only [hh,mul_le_mul_of_nonneg_right hb0 (mul_pos hq hS).le]

theorem curve9_spread_short (hb : 0 < β) (hS : 0 < S) (hV : 0 < V)
    (hy : 0 < y) (hSq : y*S ≤ q) (hVq : y*V ≤ q+y^2/2) (hstep : V-S ≤ y)
    (hh : 1.11 < β*V^2) (hw : 0.79 ≤ β*S^2) (hz : β*q ≤ 0.032) :
    1.109-2*(β*q) ≤ β*S^2 := by
  have ht' : β*y^2 ≤ 0.002 := by
    have he : β*(y*S) ≤ 0.032 := (mul_le_mul_of_nonneg_left hSq hb.le).trans hz
    linarith only [pow_le_pow_left₀ (show 0 ≤ β*(y*S) by positivity) he 2,
      mul_le_mul_of_nonneg_right hw (show 0 ≤ β*y^2 by positivity),mul_nonneg hb.le (sq_nonneg y)]
  have he : V^2-S^2 ≤ 2*q + y^2/2 := by
    linarith only [mul_le_mul_of_nonneg_right hstep (add_pos hV hS).le,hSq,hVq]
  linarith only [hh,ht',mul_le_mul_of_nonneg_left he hb.le]

set_option maxHeartbeats 1200000 in
theorem curve9_absorb (hb : 0 < β) (hb0 : β ≤ 1/250)
    (hq : 0 < q) (hS : 0 < S) (hz : β*q ≤ 0.032)
    (hs : 1.109-2*(β*q) ≤ β*S^2) :
    ∃ c : ℝ, 0 < c ∧ 1.612 ≤ c*((β*S^2-1)*S) ∧
      (1+0.04*q)*(1+c*q) < exp ((1-β)*q) := by
  have he : 1+0.99*q+0.49*q^2 ≤ exp ((1-β)*q) := by
    have hw : 0.99*q ≤ (1-β)*q := by
      linarith only [mul_le_mul_of_nonneg_right hb0 hq.le,hq]
    linarith only [(profile_tiny_exp (show 0 < 0.99*q by positivity)).1,
      exp_le_exp.mpr hw,sq_nonneg q]
  have hstep {a b : ℝ} (ha : 1/250*a^2 ≤ b) (hl : b ≤ β*S^2) : a ≤ S := by
    by_contra! hh
    have h₁ := mul_lt_mul_of_pos_left
      (pow_lt_pow_left₀ hh hS.le (show (2:ℕ) ≠ 0 by decide)) hb
    exact not_lt_of_ge ((mul_le_mul_of_nonneg_right hb0 (sq_nonneg a)).trans (ha.trans hl)) h₁
  have hcut := mul_le_mul_of_nonneg_right hb0 hq.le
  rcases le_total q 0.5 with h1|h1
  · have hh : 1.105 ≤ β*S^2 := by linarith only [hs,hcut,h1]
    have hS' : 16.6 ≤ S := hstep (by norm_num) hh
    refine ⟨0.94,by norm_num,?_,?_⟩
    · linarith only [hS',mul_le_mul_of_nonneg_right hh hS.le]
    linarith only [he,hq,sq_nonneg q]
  rcases le_total q 2 with h2|h2
  · have hh : 1.093 ≤ β*S^2 := by linarith only [hs,hcut,h2]
    have hS' : 16.4 ≤ S := hstep (by norm_num) hh
    refine ⟨1.1,by norm_num,?_,?_⟩
    · linarith only [hS',mul_le_mul_of_nonneg_right hh hS.le]
    linarith only [he,hq,mul_le_mul_of_nonneg_right h1 hq.le]
  rcases le_total q 5 with h5|h5
  · have hh : 1.069 ≤ β*S^2 := by linarith only [hs,hcut,h5]
    have hS' : 16.3 ≤ S := hstep (by norm_num) hh
    refine ⟨1.5,by norm_num,?_,?_⟩
    · linarith only [hS',mul_le_mul_of_nonneg_right hh hS.le]
    linarith only [he,hq,mul_le_mul_of_nonneg_right h2 hq.le]
  have hh : 1.045 ≤ β*S^2 := by linarith only [hs,hz]
  have hS' : 16 ≤ S := hstep (by norm_num) hh
  refine ⟨2.3,by norm_num,?_,?_⟩
  · linarith only [hS',mul_le_mul_of_nonneg_right hh hS.le]
  linarith only [he,hq,mul_le_mul_of_nonneg_right h5 hq.le]

end Selection
