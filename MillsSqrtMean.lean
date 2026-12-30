import MillsSqrt

/-! Strict convexity survives arbitrary mixtures of translates. We apply
the two-term Cauchy inequality before integration and preserve strictness
by the positivity of the pointwise gap. -/
noncomputable section
open Real Set MeasureTheory
namespace Selection

theorem sqrtLoss_mixture_step {a b U V x y : ℝ} (ha : 0 < a) (hb : 0 < b)
    (hab : a+b=1) (hU : 0 < U) (hV : 0 < V) (hne : x ≠ y) (t : ℝ) :
    U*V * normalLoss (t-(a*x+b*y)) <
      (a*U+b*V) * (a*V*normalLoss (t-x) + b*U*normalLoss (t-y)) := by
  have hxy : t-x ≠ t-y := by intro e; apply hne; linarith
  have ht := normalLoss_sqrt_strictConvex.2 (mem_univ _) (mem_univ _) hxy ha hb hab
  simp only [smul_eq_mul] at ht
  have he : a*(t-x)+b*(t-y) = t-(a*x+b*y) := by linarith [congrArg (fun z => z*t) hab]
  rw [he] at ht
  have hs := pow_lt_pow_left₀ ht (sqrt_nonneg _) (by decide : (2:ℕ) ≠ 0)
  rw [sq_sqrt (normalLoss_pos _).le] at hs
  refine (mul_lt_mul_of_pos_left hs (mul_pos hU hV)).trans_le ?_
  let u := √(normalLoss (t-x))
  let v := √(normalLoss (t-y))
  have hu : u^2 = normalLoss (t-x) := sq_sqrt (normalLoss_pos _).le
  have hv : v^2 = normalLoss (t-y) := sq_sqrt (normalLoss_pos _).le
  change U*V * (a*u+b*v)^2 ≤ _
  rw [← hu, ← hv]
  linarith [mul_nonneg (mul_pos ha hb).le (sq_nonneg (V*u-U*v))]

theorem normalLoss_sqrt_integral_strictConvex {Ω : Type*} [MeasurableSpace Ω]
    {μ : Measure Ω} [IsProbabilityMeasure μ] {M : Ω → ℝ}
    (hi : ∀ x : ℝ, Integrable (fun ω => normalLoss (M ω-x)) μ) :
    StrictConvexOn ℝ Set.univ (fun x => √(∫ ω, normalLoss (M ω-x) ∂μ)) := by
  let H := fun x ω => normalLoss (M ω-x)
  let J := fun x => ∫ ω, H x ω ∂μ
  have hJ (x : ℝ) : 0 < J x := by
    refine lt_of_le_of_ne (integral_nonneg fun _ => (normalLoss_pos _).le) ?_
    intro he
    have hz := (integral_eq_zero_iff_of_nonneg (fun _ => (normalLoss_pos _).le)
      (hi x)).mp he.symm
    obtain ⟨ω,hω⟩ := hz.exists
    exact (normalLoss_pos (M ω-x)).ne' hω
  refine ⟨convex_univ,?_⟩
  intro x _ y _ hne a b ha hb hab
  let U := √(J x)
  let V := √(J y)
  let z := a*x+b*y
  have hU : 0 < U := sqrt_pos.mpr (hJ x)
  have hV : 0 < V := sqrt_pos.mpr (hJ y)
  let L := fun ω => U*V * H z ω
  let R := fun ω => (a*U+b*V) * (a*V*H x ω + b*U*H y ω)
  have hL : Integrable L μ := (hi z).const_mul _
  have hi₁ : Integrable (fun ω => a*V*H x ω) μ := (hi x).const_mul _
  have hi₂ : Integrable (fun ω => b*U*H y ω) μ := (hi y).const_mul _
  have hR : Integrable R μ := (hi₁.add hi₂).const_mul _
  have hlt (ω : Ω) : L ω < R ω := sqrtLoss_mixture_step ha hb hab hU hV hne (M ω)
  have hstrict : (∫ ω, L ω ∂μ) < ∫ ω, R ω ∂μ := by
    refine lt_of_le_of_ne (integral_mono hL hR fun ω => (hlt ω).le) ?_
    intro he
    have hd : (∫ ω, R ω - L ω ∂μ) = 0 := by rw [integral_sub hR hL, he, sub_self]
    have hz := (integral_eq_zero_iff_of_nonneg
      (fun ω => sub_nonneg.mpr (hlt ω).le) (hR.sub hL)).mp hd
    obtain ⟨ω,hω⟩ := hz.exists
    exact (hlt ω).ne' (sub_eq_zero.mp hω)
  unfold L R at hstrict
  rw [integral_mul_left,integral_mul_left,integral_add hi₁ hi₂,
    integral_mul_left, integral_mul_left] at hstrict
  change U*V * J z < (a*U+b*V) * (a*V*J x + b*U*J y) at hstrict
  have hu : U^2 = J x := sq_sqrt (hJ x).le
  have hv : V^2 = J y := sq_sqrt (hJ y).le
  rw [← hu,← hv] at hstrict
  have hs : J z < (a*U+b*V)^2 := by
    apply lt_of_mul_lt_mul_left _ (mul_pos hU hV).le
    linarith
  have hp := add_pos (mul_pos ha hU) (mul_pos hb hV)
  have hw := sqrt_lt_sqrt (hJ z).le hs
  rw [sqrt_sq hp.le] at hw
  exact hw

end Selection
