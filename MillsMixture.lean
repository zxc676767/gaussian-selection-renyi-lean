import GaussianLevels
import Mathlib.Analysis.Convex.Slope
import Mathlib.Analysis.Convex.SpecificFunctions.Basic

/-! Increasing the power preserves strict convexity of a positive power
profile. In the price equation the relevant powers are β = α-1. -/
noncomputable section
open Set Real
namespace Selection

theorem scorePower_lift {D : Set ℝ} {J : ℝ → ℝ} {γ β : ℝ}
    (h : StrictConvexOn ℝ D (fun x => J x ^ γ))
    (hpos : ∀ x, 0 < J x) (hg : 0 < γ) (hb : γ ≤ β) :
    StrictConvexOn ℝ D (fun x => J x ^ β) := by
  have hh : 1 ≤ β / γ := (le_div_iff₀ hg).mpr (by simpa using hb)
  have hk : 0 < β / γ := zero_lt_one.trans_le hh
  have hp (x : ℝ) : 0 < J x ^ γ := rpow_pos_of_pos (hpos x) _
  have he (x : ℝ) : J x ^ β = (J x ^ γ) ^ (β / γ) := by
    rw [← rpow_mul (hpos x).le, mul_div_cancel₀ _ hg.ne']
  refine ⟨h.1,?_⟩
  intro x hx y hy hxy a b ha hb' hab
  simp only [he]
  exact (rpow_lt_rpow (hp _).le (h.2 hx hy hxy ha hb' hab) hk).trans_le
    ((convexOn_rpow hh).2 (mem_Ici.mpr (hp x).le) (mem_Ici.mpr (hp y).le)
      ha.le hb'.le hab)

theorem strictConvex_of_sqrt {J : ℝ → ℝ}
    (h : StrictConvexOn ℝ Set.univ (fun x => √(J x))) (hpos : ∀ x, 0 < J x)
    {β : ℝ} (hb : 1/2 ≤ β) :
    StrictConvexOn ℝ Set.univ (fun x => J x ^ β) := by
  have h' : StrictConvexOn ℝ Set.univ (fun x => J x ^ (1/2:ℝ)) := by
    simpa only [sqrt_eq_rpow] using h
  exact scorePower_lift h' hpos (by norm_num) hb

variable {n : ℕ} {p v : Fin n → ℝ} {α h : ℝ}

/-- Convexity is needed only on the half-line containing all active prices. -/
theorem PriceSolution.two_of_power_strictConvex (hs : PriceSolution α h p v)
    {γ : ℝ} (hg : 0 < γ) (hb : γ ≤ α-1)
    (hc : StrictConvexOn ℝ (Set.Iic 0) (fun x => gaussianJ p v x ^ γ)) :
    (positiveMasses p).card ≤ 2 := by
  have ha : 1 < α := by linarith
  have hf : StrictConvexOn ℝ (Set.Iic 0) (scorePower p v α) :=
    scorePower_lift hc (gaussianJ_pos hs.law v) hg hb
  apply hs.two_of_unequal_secants ha
  intro i j k hk hkj hji _
  obtain ⟨_,_,_,hv⟩ := hs.price
  have hj := hk.trans hkj
  have hi := hj.trans hji
  exact (hf.slope_strict_mono_adjacent (mem_Iic.mpr (hv k hk).1)
    (mem_Iic.mpr (hv i hi).1) (hs.ordered ha hk hkj) (hs.ordered ha hj hji)).ne'

theorem PriceSolution.two_of_sqrt_strictConvex (hs : PriceSolution α h p v)
    (ha : 3/2 ≤ α)
    (hc : StrictConvexOn ℝ Set.univ (fun x => √(gaussianJ p v x))) :
    (positiveMasses p).card ≤ 2 := by
  have ha' : 1 < α := by linarith
  have hf : StrictConvexOn ℝ Set.univ (scorePower p v α) :=
    strictConvex_of_sqrt hc (gaussianJ_pos hs.law v) (by linarith : 1/2 ≤ α-1)
  apply hs.two_of_unequal_secants ha'
  intro i j k hk hkj hji _
  exact (hf.slope_strict_mono_adjacent (mem_univ _) (mem_univ _)
    (hs.ordered ha' hk hkj) (hs.ordered ha' (hk.trans hkj) hji)).ne'

end Selection
