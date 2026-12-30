import Curve10Third

noncomputable section
open MeasureTheory Real
namespace Selection

set_option maxHeartbeats 600000 in
theorem curve10_integrated {K : ℝ → ℝ} (hk : MomentZoneKernel K) (y m : ℝ) (hm : 6 ≤ m) :
    deriv (deriv (deriv (momentZoneJ K))) y -
      3*m*deriv (deriv (momentZoneJ K)) y + (3*m^2+26/5)*deriv (momentZoneJ K) y -
      m^3*momentZoneJ K y ≤
      11/5*exp (1/2-m)*momentZoneJ K (y+1)+(26/5*m-28/15)*momentZoneJ K y := by
  obtain ⟨h1,e1⟩ := momentZone_first hk y
  obtain ⟨h2,e2⟩ := momentZone_second hk y
  obtain ⟨h3,e3⟩ := reg8_third hk y
  have hg := (hk.2.2 (y+1)).const_mul (11/5*exp (1/2-m))
  have hj := (hk.2.2 y).const_mul (26/5*m-28/15:ℝ)
  have hh := (h3.sub' (h2.const_mul (3*m))).add'' (h1.const_mul (3*m^2+26/5))
  have hi := (hk.2.2 y).const_mul (m^3)
  rw [e3.deriv,e2.deriv,e1.deriv,momentZoneJ,momentZoneJ]
  rw [← integral_mul_left,← integral_mul_left,← integral_mul_left,← integral_mul_left,
    ← integral_mul_left,← integral_sub h3 (h2.const_mul (3*m)),
    ← integral_add (h3.sub' (h2.const_mul (3*m))) (h1.const_mul (3*m^2+26/5)),
    ← integral_sub hh hi,← integral_add hg hj]
  refine integral_mono (hh.sub' hi) (hg.add'' hj) ?_
  intro t
  dsimp only
  rw [show t-(y+1) = t-y-1 by ring]
  linarith only [mul_le_mul_of_nonneg_left (curve10_point hm (t-y)) (hk.2.1 t).le]

variable {n : ℕ} {p : Fin n → ℝ}

set_option maxHeartbeats 600000 in
theorem gaussianM_second_curve10 (hp : Law p) (v : Fin n → ℝ) (x : ℝ)
    (h6 : 6 ≤ gaussianM p v x) :
    deriv (deriv (gaussianM p v)) x ≤ 1.8 := by
  let m := gaussianM p v x
  let J := gaussianJ p v
  have hj : 0 < J (-x) := gaussianJ_pos hp v _
  have hu : deriv (deriv (deriv J)) (-x) - 3*m*deriv (deriv J) (-x) +
      (3*m^2+26/5)*deriv J (-x) - m^3*J (-x) ≤
      11/5*exp (1/2-m)*J (-x+1)+(26/5*m-28/15)*J (-x) :=
    curve10_integrated (nearKernel hp v) (-x) m h6
  have ht := mul_le_mul_of_nonneg_left (reg8_tangent hp v x) (exp_pos (1/2-m)).le
  change exp (1/2-m)*J (-x+1) ≤ exp (1/2-m)*(exp m*J (-x)) at ht
  rw [← mul_assoc,← exp_add,show 1/2-m+m=1/2 by ring] at ht
  have hhalf : exp (1/2) ≤ 5/3 := by
    have he : exp (1/2)*exp (1/2) = exp 1 := by rw [← exp_add];norm_num
    nlinarith only [he,exp_one_lt_d9,sq_nonneg (exp (1/2)-5/3)]
  have hm : m*J (-x)=deriv J (-x) := div_mul_cancel₀ _ hj.ne'
  have he := (gaussianM_hasDerivAt hp (gaussianJ_twice hp v) x).deriv
  rw [gaussianM_second_formula hp,he]
  change 3*m*(m^2 - deriv (deriv J) (-x)/J (-x)) - m^3 +
    deriv (deriv (deriv J)) (-x) / J (-x) ≤ 1.8
  apply le_of_mul_le_mul_right _ hj
  rw [add_mul,sub_mul,div_mul_cancel₀ _ hj.ne',mul_assoc (3*m),sub_mul,
    div_mul_cancel₀ _ hj.ne']
  linarith only [hu,ht,mul_le_mul_of_nonneg_right hhalf hj.le,
    congrArg (fun z => m^2*z) hm,hm]

end Selection

