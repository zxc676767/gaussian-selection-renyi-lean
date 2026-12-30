import Power10Moments

/-! Rational test functions of the form X^j (X+B)/(X^2+C X+D).
The inequalities reduce to nonnegative polynomial coefficients. -/
noncomputable section
open Real MeasureTheory Set Filter ProbabilityTheory
open scoped Topology
namespace Selection


theorem power10_rational {x v P N D T f : ℝ} (hd : 0 < D) (hv : v ≤ 1)
    (hp : 0 ≤ N*D-P*T) (hh : f*D^2 ≤ P*(1+x)*D-(N*D-P*T)) :
    f ≤ P/D*(1+x)-(N*v*D-P*(T*v))/D^2 := by
  by_contra! h
  have h' := mul_lt_mul_of_pos_right h (pow_pos hd 2)
  have he : (P/D*(1+x)-(N*v*D-P*(T*v))/D^2)*D^2 =
      P*(1+x)*D-(N*D-P*T)*v := by
    field_simp
    ring
  rw [he] at h'
  linarith only [h',hh,mul_le_mul_of_nonneg_left hv hp]

variable {μ : Measure ℝ} {a : ℝ} {w : ℝ → ℝ}

theorem Power10Law.rational (h : Power10Law μ a w) (hs : Power10Slope a w)
    {f P N D T : ℝ → ℝ} (hf : Pg9 (fun t => f (power10X a t)))
    (hP : ∀ x, HasDerivAt P (N x) x) (hD : ∀ x, HasDerivAt D (T x) x)
    (hd : ∀ x, 0 < D x) (hz : P 0 = 0) (hn : ∀ x, 0 ≤ x → 0 ≤ P x)
    (hp : ∀ x, 0 ≤ x → 0 ≤ N x*D x-P x*T x)
    (hb : ∀ x, 0 ≤ x → f x*(D x)^2 ≤ P x*(1+x)*D x-(N x*D x-P x*T x)) :
    (∫ t, f (power10X a t) ∂μ) ≤ 0 := by
  let X := power10X a
  have hx (t : ℝ) : HasDerivAt X (millsV t) t := (millsL_deriv t).sub_const _
  have hx' (t : ℝ) (ht : a ≤ t) : 0 ≤ X t :=
    sub_nonneg.mpr (millsL_strict.monotone ht)
  have hG (t : ℝ) : HasDerivAt (fun u => P (X u) / D (X u))
      ((N (X t)*millsV t*D (X t) - P (X t)*(T (X t)*millsV t))/(D (X t))^2) t :=
    ((hP (X t)).comp t (hx t)).div ((hD (X t)).comp t (hx t)) (hd (X t)).ne'
  apply h.test hs hf hG
  · simp [X,power10X,hz]
  · exact fun t ht => div_nonneg (hn _ (hx' t ht)) (hd _).le
  exact fun t ht => power10_rational (hd _) (millsV_lt_one t).le (hp _ (hx' t ht))
    (hb _ (hx' t ht))

theorem power10_den {C D : ℝ} (hp : C^2 < 4*D) (x : ℝ) : 0 < x^2+C*x+D := by
  linarith only [hp,sq_nonneg (2*x+C)]

theorem power10_den_deriv (C D x : ℝ) :
    HasDerivAt (fun y => y^2+C*y+D) (2*x+C) x := by
  simpa using ((((hasDerivAt_id' x).pow 2).add ((hasDerivAt_id' x).const_mul C)).add_const D)

set_option maxHeartbeats 1200000
theorem Power10Law.sharp_mean [IsProbabilityMeasure μ] (h : Power10Law μ a w) (hs : Power10Slope a w) :
    (∫ t, power10X a t ∂μ) ≤ 0.53 := by
  have hX := power10_xpg a
  have hd (x : ℝ) : HasDerivAt (fun y => y*(y+2.226)) (x+2.226+x) x := by
    simpa using (hasDerivAt_id' x).mul ((hasDerivAt_id' x).add_const 2.226)
  have hi := h.rational hs (f := fun x => x-0.53) (hX.sub (Pg9.cn 0.53))
    hd (power10_den_deriv 3.756 4.2) (power10_den (by norm_num)) (by norm_num)
    (fun x hx => by positivity)
    (fun x hx => by linarith only [hx,sq_nonneg x])
    (fun x hx => by linarith only [hx,sq_nonneg x,pow_nonneg hx 3])
  rw [integral_sub (h.finite hX) (integrable_const _)] at hi
  rw [integral_const] at hi
  simpa using sub_nonpos.mp hi

theorem Power10Law.sharp_second (h : Power10Law μ a w) (hs : Power10Slope a w) :
    (∫ t, (power10X a t)^2 ∂μ) ≤ 0.91*(∫ t, power10X a t ∂μ) := by
  have hX := power10_xpg a
  have hd (x : ℝ) : HasDerivAt (fun y => y^2*(y+2.366)) (2*x*(x+2.366)+x^2) x := by
    simpa using ((hasDerivAt_id' x).pow 2).mul ((hasDerivAt_id' x).add_const 2.366)
  have hi := h.rational hs (f := fun x => x^2-0.91*x)
    ((hX.pow 2).sub ((Pg9.cn 0.91).mul hX))
    hd (power10_den_deriv 4.276 5.2) (power10_den (by norm_num)) (by norm_num)
    (fun x hx => by positivity)
    (fun x hx => by linarith only [hx,sq_nonneg x,pow_nonneg hx 3,pow_nonneg hx 4])
    (fun x hx => by linarith only [sq_nonneg x,pow_nonneg hx 3,pow_nonneg hx 4])
  rw [integral_sub (h.finite (hX.pow 2)) ((h.finite hX).const_mul _),integral_mul_left] at hi
  exact sub_nonpos.mp hi

theorem Power10Law.sharp_third (h : Power10Law μ a w) (hs : Power10Slope a w) :
    (∫ t, (power10X a t)^3 ∂μ) ≤ 1.22*(∫ t, (power10X a t)^2 ∂μ) := by
  have hX := power10_xpg a
  have hd (x : ℝ) : HasDerivAt (fun y => y^3*(y+2.44)) (3*x^2*(x+2.44)+x^3) x := by
    simpa using ((hasDerivAt_id' x).pow 3).mul ((hasDerivAt_id' x).add_const 2.44)
  have hi := h.rational hs (f := fun x => x^3-1.22*x^2)
    ((hX.pow 3).sub ((Pg9.cn 1.22).mul (hX.pow 2)))
    hd (power10_den_deriv 4.66 6) (power10_den (by norm_num)) (by norm_num)
    (fun x hx => by positivity)
    (fun x hx => by linarith only [sq_nonneg x,pow_nonneg hx 3,pow_nonneg hx 4,pow_nonneg hx 5])
    (fun x hx => by linarith only [pow_nonneg hx 3,pow_nonneg hx 4,pow_nonneg hx 5])
  rw [integral_sub (h.finite (hX.pow 3)) ((h.finite (hX.pow 2)).const_mul _),
    integral_mul_left] at hi
  exact sub_nonpos.mp hi

end Selection
