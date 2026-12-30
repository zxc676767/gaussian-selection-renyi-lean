import Gap8Growth

/-! A polynomial certificate for one-sided expectations. Only the
target moment needs to be integrable. -/
noncomputable section
open Real MeasureTheory Set Filter ProbabilityTheory
open scoped Topology
namespace Selection


variable {n : ℕ} {p v : Fin n → ℝ} {x : ℝ} {f g : ℝ → ℝ}

def Gap8Bound (p v : Fin n → ℝ) (x : ℝ) (f : ℝ → ℝ) : Prop :=
  ∃ A D : ℝ → ℝ, Gap8Growth A ∧ Continuous D ∧ (∀ t, HasDerivAt A (D t) t) ∧
    ∀ t, f t ≤ D t - A t * (millsL t - gaussianReverseSum p v (t-x))

theorem Gap8Bound.mono (hg : Gap8Bound p v x g) (h : ∀ t, f t ≤ g t) :
    Gap8Bound p v x f := by
  obtain ⟨a,d,ha,hd,he,hb⟩ := hg
  exact ⟨a,d,ha,hd,he,fun t => (h t).trans (hb t)⟩

theorem Gap8Bound.add (hf : Gap8Bound p v x f) (hg : Gap8Bound p v x g) :
    Gap8Bound p v x (fun t => f t + g t) := by
  obtain ⟨a,d,ha,hd,he,hb⟩ := hf
  obtain ⟨b,e,hb',he',hd',hc⟩ := hg
  refine ⟨fun t => a t+b t,fun t => d t+e t,ha.add hb',hd.add he',
    fun t => (he t).add (hd' t),?_⟩
  intro t
  dsimp only
  linarith only [hb t,hc t]

theorem Gap8Bound.scale (hf : Gap8Bound p v x f) {k : ℝ} (hk : 0 ≤ k) :
    Gap8Bound p v x (fun t => k * f t) := by
  obtain ⟨a,d,ha,hd,he,hb⟩ := hf
  refine ⟨fun t => k*a t,fun t => k*d t,(gap8_const k).mul ha,
    continuous_const.mul hd,fun t => (he t).const_mul k,?_⟩
  intro t
  dsimp only
  linarith only [mul_le_mul_of_nonneg_left (hb t) hk]

theorem gap8_density_deriv (p v : Fin n → ℝ) (x t : ℝ) :
    HasDerivAt (nearDensity p v x)
      (-(nearDensity p v x t)*(millsL t-gaussianReverseSum p v (t-x))) t := by
  have hk := (fisher_K_deriv p v (t-x)).comp t ((hasDerivAt_id' t).sub_const x)
  convert (hk.mul (gaussianOmega_deriv t)).div_const (gaussianJ p v (-x)) using 1
  simp only [nearDensity,Function.comp_def,millsL]
  ring

theorem Gap8Bound.integral (hb : Gap8Bound p v x f)
    (hp : Law p) (h0 : ∃ i, 0 < p i ∧ v i = 0) (hx : 0 ≤ x)
    (hi : Integrable (fun t => nearDensity p v x t * f t)) :
    (∫ t, nearDensity p v x t * f t) ≤ 0 := by
  obtain ⟨a,d,ha,hd,he,hb⟩ := hb
  let F := nearDensity p v x
  let U := fun t => F t * (d t - a t * (millsL t - gaussianReverseSum p v (t-x)))
  have hU (t : ℝ) : HasDerivAt (fun s => F s * a s) (U t) t := by
    convert (gap8_density_deriv p v x t).mul (he t) using 1
    unfold U F
    ring
  have hc : Continuous U := by
    have hF : Continuous F := continuous_iff_continuousAt.mpr fun t =>
      (gap8_density_deriv p v x t).continuousAt
    have hA := continuous_iff_continuousAt.mpr fun t => (he t).continuousAt
    have hL := continuous_iff_continuousAt.mpr fun t => (millsL_deriv t).continuousAt
    exact hF.mul (hd.sub (hA.mul (hL.sub ((reverse_continuous p v).comp
      (continuous_id.sub continuous_const)))))
  have hlim := (gap8_vanish hp h0 hx ha id (fun _ => rfl)).sub
    (gap8_vanish hp h0 hx ha (fun x => -x) abs_neg)
  rw [sub_zero] at hlim
  have ht := intervalIntegral_tendsto_integral hi
    (show Tendsto (fun t : ℝ => -t) atTop atBot from tendsto_neg_atTop_atBot) tendsto_id
  apply le_of_tendsto_of_tendsto ht hlim
  filter_upwards [eventually_ge_atTop (0:ℝ)] with t ht0
  have hj : IntervalIntegrable U volume (-t) t := hc.intervalIntegrable (-t) t
  apply (intervalIntegral.integral_mono (neg_le_self ht0) hi.intervalIntegrable hj
    (fun s => mul_le_mul_of_nonneg_left (hb s) (gap8_density_pos hp _ _ _).le)).trans_eq
  exact intervalIntegral.integral_eq_sub_of_hasDerivAt (fun s _ => hU s) hj

end Selection
