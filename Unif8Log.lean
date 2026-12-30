import Gap8Barrier
import Mathlib.Data.Complex.ExponentialBounds

noncomputable section
open Real Set Finset
namespace Selection
variable {n : ℕ} {u c : Fin n → ℝ} {α h T η p q x y β : ℝ} {i j k : Fin n}

theorem unif8_escape_log {m a s : ℝ} (hm : 0 < m) (hb : 0 < β) (hb0 : β ≤ 1/10^9)
    (hu : 0.00002 ≤ β*m^2) (hh : β*m*a ≤ 1) (hs : s ≤ a) :
    130 ≤ m ∧ s ≤ 50000*m := by
  constructor
  · by_contra! h
    have h1 := pow_lt_pow_left₀ h hm.le (by decide : (2:ℕ) ≠ 0)
    linarith only [hu,mul_le_mul_of_nonneg_right hb0 (sq_nonneg m),h1]
  apply hs.trans
  apply le_of_mul_le_mul_left _ (mul_pos hb hm)
  linarith only [hu,hh]

theorem unif8_exponential : (50000:ℝ) + 1 < exp 12 := by
  have he := pow_le_pow_left₀ (by norm_num : (0:ℝ) ≤ 2.7)
    (show (2.7:ℝ) ≤ exp 1 by linarith [exp_one_gt_d9]) 12
  rw [← exp_nat_mul] at he
  norm_num at he
  linarith

theorem unif8_flat {m d : ℝ} (hm : 130 ≤ m) (hd : m*(1-d) ≤ 9) :
    0 ≤ d-1+10*(d/m) := by
  have ht : 0.9 ≤ d := by
    by_contra! h
    linarith only [hd,hm,mul_lt_mul_of_pos_left h (by linarith : 0 < m)]
  apply nonneg_of_mul_nonneg_left _ (by linarith : 0 < m)
  rw [add_mul,mul_assoc,div_mul_cancel₀ _ (by linarith : m ≠ 0)]
  linarith

theorem PriceSolution.unif8_barrier (hs : PriceSolution α h u c) (hu : 130 ≤ gaussianM u c 0)
    {s : ℝ} (ht : 0 ≤ s) (ha : s ≤ 50000 * gaussianM u c 0) :
    5/4 ≤ gaussianM u c s-s := by
  by_contra! hbad
  let M := gaussianM u c
  have hp : ∀ z, 0 < M z := gaussianM_pos hs.law c
  have hc := (gaussianM_smooth hs.law c).1
  obtain ⟨y,hy,he⟩ := intermediate_value_Icc ht (continuous_id.sub hc.continuous).continuousOn
    (show -(5/4) ∈ Icc (0-M 0) (s-M s) from
      ⟨by unfold M; linarith only [hu],by unfold M; linarith only [hbad]⟩)
  change y-M y = -(5/4) at he
  have hy0 : 0 < y := by
    rcases hy.1.eq_or_lt with h|h
    · rw [← h] at he
      unfold M at he
      linarith only [hu,he]
    exact h
  let F := fun z => M z-z+10*log (M z)
  have hd (z : ℝ) :
      HasDerivAt F (deriv M z-1+10*(deriv M z/M z)) z :=
    ((hc z).hasDerivAt.sub (hasDerivAt_id' z)).add
      (((hc z).hasDerivAt.log (hp z).ne').const_mul 10)
  obtain ⟨z,hz,hdz⟩ := exists_hasDerivAt_eq_slope F
    (fun z => deriv M z-1+10*(deriv M z/M z)) hy0
    (fun t _ => (hd t).continuousAt.continuousWithinAt) (fun t _ => hd t)
  have hhi : 130 ≤ M z := hu.trans ((gaussianM_increasing hs.law c) hz.1).le
  have hzi : 5/4 ≤ M z-z := by
    have h : M y-y < M z-z := gaussianM_difference hs.law c hz.2
    linarith only [h,he]
  obtain ⟨_,_,_,hv⟩ := hs.price
  have ht' := gap8_flat hs.law (fun i hi => (hv i hi).1) hs.top hz.1.le
    (show 64 ≤ M z by linarith only [hhi]) hzi
  have hl := unif8_flat hhi ht'
  change deriv M z-1+10*(deriv M z/M z) = _ at hdz
  change 0 ≤ deriv M z-1+10*(deriv M z/M z) at hl
  rw [hdz,sub_zero,le_div_iff₀ hy0] at hl
  have hr : log (M y/M 0) ≤ 12 := by
    rw [log_le_iff_le_exp (div_pos (hp _) (hp _)),div_le_iff₀ (hp _)]
    change s ≤ 50000*M 0 at ha
    change 130 ≤ M 0 at hu
    linarith only [hy.2,he,ha,hu,mul_lt_mul_of_pos_right unif8_exponential (hp 0)]
  rw [log_div (hp y).ne' (hp 0).ne'] at hr
  change 130 ≤ M 0 at hu
  unfold F at hl
  linarith only [hr,hl,he,hu]

end Selection
