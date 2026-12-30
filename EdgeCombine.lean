import EdgeData
import EdgeTrap
import EdgeCost
import EdgeHigh
import EdgeSmooth
import EdgeSmoothMass
import EdgeCancel

noncomputable section
open Set Real SharpGap
namespace Selection
variable {n : ℕ} {u c : Fin n → ℝ} {i j : Fin n} {β p q x y Λ b : ℝ}

theorem EdgeData.first (d : EdgeData u c i j β p q x y Λ b) :
    let S := gaussianM u c x
    let U := gaussianM u c 0
    p ≤ S*x ∧ S*x ≤ p + x^2/2 ∧ 9/8 ≤ S ∧ U ≤ S ∧ S ≤ U+x := by
  have hu := d.law
  have hx := d.hx
  have hl := d.hl
  have hz := logGap_zero _ (gaussianJ_pos hu c 0)
  have hneg := neg_neg_of_pos hx
  obtain ⟨h1,h2⟩ := secRate_bounds hu c hneg.le
  rw [secRate,if_neg hneg.ne,sub_neg_eq_add,zero_add] at h1 h2
  unfold logGap at hl
  rw [hl] at h1 h2
  have hp : p ≤ gaussianM u c x * x := by
    obtain ⟨t,ht,he⟩ := exists_hasDerivAt_eq_slope (logGap (gaussianJ u c)) (gaussianM u c)
      hx (fun t _ => (gaussianLogGap_deriv hu c t).continuousAt.continuousWithinAt)
      (fun t _ => gaussianLogGap_deriv hu c t)
    rw [show logGap (gaussianJ u c) x = p from hl,hz,sub_zero,sub_zero] at he
    exact (div_le_iff₀ hx).mp (he.symm.trans_le ((gaussianM_increasing hu c) ht.2).le)
  refine ⟨hp,?_,le_of_mul_le_mul_right (d.hp0.trans hp) hx,
    ((gaussianM_increasing hu c) hx).le,?_⟩
  · rw [gaussianM]
    linarith only [(le_div_iff₀ hx).mp (sub_le_iff_le_add.mpr h1)]
  linarith only [show gaussianM u c x-x < gaussianM u c 0-0 from gaussianM_difference hu c hx]

theorem EdgeData.params (d : EdgeData u c i j β p q x y Λ b) :
    ∃ W : ℝ, 0 < W ∧ W*(exp (β*p)-1) = x ∧ W*(1-exp (-(β*q))) = y ∧
      β*p*y ≤ x := by
  have hb : 0 < β := by linarith only [d.hβ]
  let W := Λ/β
  have hw : 0 < W := div_pos d.hΛ hb
  have h1 : W*(exp (β*p)-1) = x := by
    unfold W
    rw [div_mul_eq_mul_div,← d.hxΛ,mul_div_cancel_left₀ _ hb.ne']
  have h2 : W*(1-exp (-(β*q))) = y := by
    unfold W
    rw [div_mul_eq_mul_div,← d.hyΛ,mul_div_cancel_left₀ _ hb.ne']
  refine ⟨W,hw,h1,h2,?_⟩
  have ht : y < W := by linarith only [h2,mul_pos hw (exp_pos (-(β*q)))]
  linarith only [h1,mul_le_mul_of_nonneg_left (add_one_le_exp (β*p)) hw.le,
    mul_lt_mul_of_pos_left ht (mul_pos hb d.hp)]

theorem EdgeData.cancel (d : EdgeData u c i j β p q x y Λ b)
    {K : ℝ} (hK : 0 ≤ K) (hk : ∀ t ∈ Icc 0 x, deriv (deriv (gaussianM u c)) t ≤ K) :
    let S := gaussianM u c x
    let V := gaussianM u c (x+y)
    exp ((1-β)*q)*(S*exp (β*q)/V-Λ*S) ≤
        4/9*(x+2*y)+(4*K/27+1/8+4*S/9)*y^2 := by
  obtain ⟨hp,hps,hs,ht⟩ := edge_trap d.law d.hx d.hl hk
  have hu := gaussianM_pos d.law c 0
  have hd : ((middleLabels (positiveSupport u) i j).card : ℝ) = 1 ∨ 1 ≤ Λ*gaussianM u c x := by
    rcases d.hsign with h|h
    · left; exact_mod_cast h
    exact Or.inr h
  have he : Λ*gaussianM u c x*(exp (β*p)-1) = β*x*gaussianM u c x := by
    rw [d.hxΛ]
    ring
  exact edge_cancel d.hβ d.hβ' d.hx d.hy hu ((gaussianM_increasing d.law c) d.hx).le
    d.hm hd hK d.hp0 d.hU hp hps hs ht he rfl d.ht

theorem EdgeData.tail (d : EdgeData u c i j β p q x y Λ b) (hj : gaussianJ u c (-x) = b)
    (hq : 16 ≤ q) (hx : x < 0.1)
    (hv : y*gaussianM u c (x+y) ≤ 7*q/3 ∨ (20 ≤ q ∧ y*gaussianM u c (x+y) ≤ 3*q)) :
    False := by
  obtain ⟨hpS,_,_,_,hSU⟩ := d.first
  obtain ⟨W,hw,h1,h2,_⟩ := d.params
  have hb : 0 < β := by linarith only [d.hβ]
  have hb' := edge_product d.hx d.hy hb hw h1 h2 d.hU
  have ht : 0.365 ≤ β*y := by
    linarith only [mul_le_mul_of_nonneg_right d.hβ d.hy.le,hx,d.hg]
  have hu : gaussianM u c 0 ≤ 2.8 := by
    linarith only [hb',mul_le_mul_of_nonneg_right ht (gaussianM_pos d.law c 0).le]
  have hs : gaussianM u c x ≤ 3 := by linarith only [hu,hx,hSU]
  have hp : p < 0.3 := by linarith only [hpS,mul_le_mul_of_nonneg_right hs d.hx.le,hx]
  have hm := edge_smooth_mass d.law d.hi d.hj d.hne d.hb hp (by linarith only [hq])
    d.hmid d.h1 d.h2 d.h3 hs
  have hk := edge_smooth d.law d.hb hj hs hm
  have he : Λ*gaussianM u c x*(exp (β*p)-1) = β*x*gaussianM u c x := by
    rw [d.hxΛ]
    ring
  have hd := edge_D_lower hb d.hβ' d.hp hp.le hpS he
  have hf := edge_tail_cost d.hβ d.hβ' hq d.hy (gaussianM_pos d.law c x)
    (gaussianM_pos d.law c (x+y)) d.hΛ hd d.hyΛ hv
  exact edge_tail_contra hq hx.le d.hsq hs hf (d.cancel (by norm_num : (0:ℝ) ≤ 740) hk)

end Selection