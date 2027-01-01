import Gauss15Ray

noncomputable section
open Set MeasureTheory
namespace Selection

def gauss15Rate (a b u v : ℂ) (t : ℝ) :=
  u*gauss15Edge (a*t) (b*t)+a*gauss15Slope (a*t) (b*t) (u*t) (v*t) +
   (v*gauss15Edge (b*t) (a*t)+b*gauss15Slope (b*t) (a*t) (v*t) (u*t))

theorem gauss15_rate_cont {X : Type*} [TopologicalSpace X] {a b : X → ℂ}
    {t : X → ℝ} (ha : Continuous a) (hb : Continuous b) (ht : Continuous t) (u v : ℂ) :
    Continuous (fun z => gauss15Rate (a z) (b z) u v (t z)) := by
  have A := ha.mul (Complex.continuous_ofReal.comp ht)
  have B := hb.mul (Complex.continuous_ofReal.comp ht)
  have U := (continuous_const (y := u)).mul (Complex.continuous_ofReal.comp ht)
  have V := (continuous_const (y := v)).mul (Complex.continuous_ofReal.comp ht)
  exact ((continuous_const.mul (gauss15_edge_continuous A B)).add
    (ha.mul (gauss15_slope_continuous A B U V))).add
    ((continuous_const.mul (gauss15_edge_continuous B A)).add
      (hb.mul (gauss15_slope_continuous B A V U)))

theorem gauss15_ray_deriv {a b : ℂ → ℂ} {u v z : ℂ}
    (ha : HasDerivAt a u z) (hb : HasDerivAt b v z) (t : ℝ) :
    HasDerivAt (fun w => gauss15Ray (a w) (b w) t) (gauss15Rate (a z) (b z) u v t) z :=
  (ha.mul (gauss15_edge_deriv (ha.mul_const (t:ℂ)) (hb.mul_const (t:ℂ)))).add
   (hb.mul (gauss15_edge_deriv (hb.mul_const (t:ℂ)) (ha.mul_const (t:ℂ))))

set_option maxHeartbeats 550000 in
theorem gauss15_rate_deriv (a b u v : ℂ) (t : ℝ) :
    HasDerivAt (fun s : ℝ => (s:ℂ)*(u*gauss15Edge (a*s) (b*s)+v*gauss15Edge (b*s) (a*s)))
      (gauss15Rate a b u v t) t := by
  have A : HasDerivAt (fun z : ℂ => a*z) a (t:ℂ) := by
    simpa only [mul_one] using (hasDerivAt_id' (t:ℂ)).const_mul a
  have B : HasDerivAt (fun z : ℂ => b*z) b (t:ℂ) := by
    simpa only [mul_one] using (hasDerivAt_id' (t:ℂ)).const_mul b
  have H := (Complex.ofRealCLM.hasDerivAt (x := t)).mul
    (((gauss15_edge_deriv A B).const_mul u).add ((gauss15_edge_deriv B A).const_mul v)).comp_ofReal
  convert H using 1
  unfold gauss15Rate gauss15Slope
  simp only [Complex.ofRealCLM_apply,Complex.ofReal_one,one_mul]
  rw [gauss15_r_swap (b*t) (a*t)]
  ring

theorem gauss15_rate_integral (a b u v : ℂ) :
    (∫ t in (0:ℝ)..1, gauss15Rate a b u v t) =
      u*gauss15Edge a b+v*gauss15Edge b a := by
  have h : Continuous (gauss15Rate a b u v) :=
    gauss15_rate_cont continuous_const continuous_const continuous_id u v
  rw [intervalIntegral.integral_eq_sub_of_hasDerivAt (fun t _ => gauss15_rate_deriv a b u v t)
    (h.intervalIntegrable _ _)]
  simp

theorem gauss15_p_deriv {a b : ℂ → ℂ} {u v : ℂ}
    (ha : ∀ z, HasDerivAt a u z) (hb : ∀ z, HasDerivAt b v z) (z : ℂ) :
    HasDerivAt (fun w => gauss15P (a w) (b w))
      (u*gauss15Edge (a z) (b z)+v*gauss15Edge (b z) (a z)) z := by
  have ha' : Continuous a := continuous_iff_continuousAt.mpr fun w => (ha w).continuousAt
  have hb' : Continuous b := continuous_iff_continuousAt.mpr fun w => (hb w).continuousAt
  let F := fun w => gauss15Ray (a w) (b w)
  let D := fun w => gauss15Rate (a w) (b w) u v
  have hF : Continuous (Function.uncurry F) :=
    gauss15_ray_continuous (ha'.comp continuous_fst) (hb'.comp continuous_fst) continuous_snd
  have hD : Continuous (Function.uncurry D) :=
    gauss15_rate_cont (ha'.comp continuous_fst) (hb'.comp continuous_fst) continuous_snd u v
  rw [←gauss15_rate_integral]
  exact (gauss15_under hF hD (fun w t => gauss15_ray_deriv (ha w) (hb w) t) z).const_add (1/3:ℂ)

end Selection