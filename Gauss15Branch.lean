import Gauss15Path
import Gauss15Lift

noncomputable section
open Complex Set MeasureTheory Filter
open scoped Topology
namespace Selection

variable {a b : ℂ}

theorem gauss15_exp (hs : Gauss15Safe a b) : exp (gauss15L a b) = gauss15P a b := by
  have hg : Continuous (gauss15D a b) :=
    gauss15_d_continuous continuous_const continuous_const continuous_id (fun _ => hs)
  have hc : exp (log (1/3)) = gauss15P (a*(0:ℝ)) (b*(0:ℝ)) := by
    rw [exp_log (by norm_num : (1/3:ℂ) ≠ 0)]
    simp [gauss15P,gauss15Ray]
  have h (t : ℝ) (ht : t ∈ Icc (0:ℝ) 1) :
      HasDerivAt (fun s : ℝ => gauss15P (a*s) (b*s))
        (gauss15P (a*t) (b*t)*gauss15D a b t) t := by
    unfold gauss15D
    rw [gauss15_clip_eq ht]
    dsimp only
    rw [mul_div_cancel₀ _ (hs t ht)]
    exact gauss15_path a b t
  have he := gauss15_lift hc hg h
  simpa only [ofReal_one,mul_one,gauss15L] using he

theorem gauss15_l_real (x y : ℝ) : gauss15L x y = (Real.log (tri8Prob x y):ℂ) := by
  let f := fun t : ℝ =>
    let s := gauss15Clip t
    (x*tri8Weight (x*s) (y*s)+y*tri8Weight (y*s) (x*s))/tri8Prob (x*s) (y*s)
  have hd : gauss15D x y = (fun t => (f t:ℂ)) := by
    funext t
    simp only [f,gauss15D,gauss15Ray,ofReal_div,ofReal_add,ofReal_mul,
      ←gauss15_edge_real,←gauss15_p_real]
  let c := Real.log (1/3) + ∫ t in (0:ℝ)..1, f t
  have hc : gauss15L x y = c := by
    unfold c gauss15L
    rw [hd,intervalIntegral.integral_ofReal,ofReal_add,
      ofReal_log (by norm_num : (0:ℝ) ≤ 1/3),ofReal_div,ofReal_one,ofReal_ofNat]
  have he := gauss15_exp (gauss15_safe_real x y)
  rw [hc,←ofReal_exp,gauss15_p_real,ofReal_inj] at he
  rw [hc,←he,Real.log_exp]

def gauss15U (t : ℝ) (a b : ℂ) := exp (gauss15L a b * t)

theorem gauss15_u_real (t x y : ℝ) :
    gauss15U t x y = ((tri8Prob x y)^t:ℝ) := by
  have hp : 0 < tri8Prob x y := by rw [←tri8_mass_eval]; exact tri8_mass_pos _ _
  rw [gauss15U,gauss15_l_real,Real.rpow_def_of_pos hp,ofReal_exp,ofReal_mul]

theorem gauss15_root {t : ℝ} {m : ℕ} (ht : (m:ℝ)*t = 1)
    (hs : Gauss15Safe a b) : gauss15U t a b ^ m = gauss15P a b := by
  have h : (m:ℂ)*t = 1 := by exact_mod_cast ht
  rw [gauss15U,←exp_nat_mul,mul_left_comm,h,mul_one,gauss15_exp hs]

theorem gauss15_u_deriv {L P : ℂ → ℂ} {z v : ℂ} (t : ℝ) (hc : ContinuousAt L z)
    (he : ∀ᶠ w in 𝓝 z, exp (L w) = P w) (hp : HasDerivAt P v z) :
    HasDerivAt (fun w => exp (L w*t)) (exp (L z*t)*(v/P z*t)) z :=
  ((gauss15_log_deriv hc he hp).mul_const (t:ℂ)).cexp

end Selection