import StrongShortScale
import Mathlib.Analysis.Convex.Deriv

/-! Strict inequalities at both ends of an affine price secant.
The domain of convexity only needs to reach the larger price. -/
noncomputable section
open Real Set
namespace Selection

variable {n : ℕ} {p c : Fin n → ℝ} {α h T η : ℝ} {i k : Fin n}

theorem PriceSolution.endpoint_slopes (hs : PriceSolution α h p c) (ha : 24/17 ≤ α)
    (hi : 0 < p i) (hk : p i < p k) (hT : 0 < T)
    (hc : ∀ l ∈ positiveSupport p, c l = η + T*(p l)^(α-1)) :
    T*((α-1)*(p i)^(α-1-1) * deriv (gaussianJ p c) (c i)) < 1 ∧
    1 < T*((α-1)*(p k)^(α-1-1) * deriv (gaussianJ p c) (c k)) := by
  have hpk := hi.trans hk
  have horder := hs.ordered (by linarith : 1 < α) hi hk
  have hf : StrictConvexOn ℝ (Iic (c k)) (scorePower p c α) :=
    scorePower_lift (gaussianJ_strong_convex hs.law hpk c) (gaussianJ_pos hs.law c)
      (by norm_num : (0:ℝ) < 7/17) (by linarith)
  have hd (l : Fin n) (hl : 0 < p l) : HasDerivAt (scorePower p c α)
      ((α-1)*(p l)^(α-1-1) * deriv (gaussianJ p c) (c l)) (c l) := by
    rw [hs.mass l hl, mul_comm _ (deriv _ _), ← mul_assoc]
    exact (gaussianJ_differentiable hs.law c (c l)).hasDerivAt.rpow_const
      (Or.inl (gaussianJ_pos hs.law c (c l)).ne')
  have he : slope (scorePower p c α) (c i) (c k) = 1 / T := by
    rw [slope_def_field, scorePower, scorePower, ← hs.mass i hi, ← hs.mass k hpk,
      div_eq_div_iff (sub_pos.mpr horder).ne' hT.ne',
      hc i (mem_positiveSupport.mpr hi), hc k (mem_positiveSupport.mpr hpk)]
    ring
  have hl := hf.lt_slope_of_hasDerivAt (mem_Iic.mpr horder.le) (mem_Iic.mpr le_rfl)
    horder (hd i hi)
  have hr := hf.slope_lt_of_hasDerivAt (mem_Iic.mpr horder.le) (mem_Iic.mpr le_rfl)
    horder (hd k hpk)
  rw [he, lt_div_iff₀ hT, mul_comm _ T] at hl
  rw [he, div_lt_iff₀ hT, mul_comm _ T] at hr
  exact ⟨hl,hr⟩

theorem PriceSolution.small_slope (hs : PriceSolution α h p c) (ha : 24/17 ≤ α)
    (hi : 0 < p i) (hk : p i < p k) (hT : 0 < T)
    (hc : ∀ l ∈ positiveSupport p, c l = η + T*(p l)^(α-1)) :
    T*((α-1)*(p i)^(α-1-1) * deriv (gaussianJ p c) (c i)) < 1 :=
  (hs.endpoint_slopes ha hi hk hT hc).1

end Selection
