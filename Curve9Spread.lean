import Unif8Cost
import Reg8Shift

noncomputable section
open Real Set
namespace Selection
variable {β S V y q x p U : ℝ}

theorem curve9_spread (hb : 0 < β) (hb0 : β ≤ 1/1000)
    (hU : β*U^2 ≤ 0.1) (hSq : y*S ≤ q) (hVq : y*V ≤ 3*q)
    (hS : 0 < S) (hV : 0 < V) (hy : 0 < y)
    (hcap : y*V ≤ q+y^2/2) (hstep : V-S ≤ y)
    (hleft : S^2-U^2 < 2*1*p)
    (hr : β*q ≤ 0.005 ∨ q ≤ 20)
    (hh : 1.07 < β*V^2) (hh' : β ≤ 1/4000 ∨ 1.11 < β*V^2) :
    β*q ≤ 0.02 ∧ 2.2 ≤ (β*S^2-1)*S ∧ 1/3 ≤ β*p := by
  have hq : 0 < q := (mul_pos hy hS).trans_le hSq
  have ht : β*q ≤ 0.02 := by
    rcases hr with h|h
    · linarith only [h]
    linarith only [h,mul_le_mul_of_nonneg_right hb0 hq.le]
  have hsq : 1.03 ≤ β*S^2 ∧ 2.2 ≤ (β*S^2-1)*S := by
    rcases hh' with hl|hl
    · have hz : β*q ≤ 0.005 := by
        rcases hr with h|h
        · exact h
        linarith only [h,mul_le_mul_of_nonneg_right hl hq.le]
      have hs := reg8_small_score hb hS hV hSq hVq hstep hh hz
      have hs' : 60 ≤ S := by
        by_contra! he
        have hw := mul_le_mul_of_nonneg_left (pow_le_pow_left₀ hS.le he.le 2) hb.le
        linarith only [hs,hw,hl]
      constructor
      · linarith only [hs]
      linarith only [mul_le_mul_of_nonneg_right hs hS.le,hs']
    have hd := mul_le_mul_of_nonneg_right hstep (add_pos hV hS).le
    have hw : 1.03 ≤ β*S^2 := by
      have he : V^2-S^2 ≤ 4*q := by linarith only [hd,hSq,hVq]
      linarith only [hl,ht,mul_le_mul_of_nonneg_left he hb.le]
    have ht' : β*y^2 ≤ 0.0004 := by
      have he : β*(y*S) ≤ 0.02 := (mul_le_mul_of_nonneg_left hSq hb.le).trans ht
      linarith only [pow_le_pow_left₀ (show 0 ≤ β*(y*S) by positivity) he 2,
        mul_le_mul_of_nonneg_right hw (show 0 ≤ β*y^2 by positivity),mul_nonneg hb.le (sq_nonneg y)]
    have hw' : 1.069 ≤ β*S^2 := by
      have he : V^2-S^2 ≤ 2*q + y^2/2 := by linarith only [hd,hSq,hcap]
      linarith only [hl,ht,ht',mul_le_mul_of_nonneg_left he hb.le]
    have hs' : 32 ≤ S := by
      by_contra! he
      have h1 := mul_le_mul_of_nonneg_left (pow_le_pow_left₀ hS.le he.le 2) hb.le
      linarith only [hw',h1,hb0]
    exact ⟨hw,by linarith only [mul_le_mul_of_nonneg_right hw' hS.le,hs']⟩
  exact ⟨ht,hsq.2,by linarith only [hsq.1,mul_lt_mul_of_pos_left hleft hb,hU]⟩

end Selection
