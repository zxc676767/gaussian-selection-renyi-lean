import RenyiLaw
import Mathlib.Analysis.SpecialFunctions.Pow.Deriv
import Mathlib.Analysis.Convex.Deriv
import Mathlib.Tactic.FieldSimp

/-! A transfer between two active masses pays for introducing a new label.
The estimate covers both a uniform face and unequal active masses. -/
noncomputable section
open Filter Set
open scoped Topology
namespace Selection

def powerD (α x : ℝ) := α * x ^ (α - 1)

variable {a b t α K ℓ : ℝ}

theorem powerD_pos (hα : 1 < α) (ha : 0 < a) : 0 < powerD α a :=
  mul_pos (by linarith) (Real.rpow_pos_of_pos ha _)

theorem power_tangent (hα : 1 < α) (ha : 0 ≤ a) (hb : 0 ≤ b) :
    a ^ α + powerD α a * (b-a) ≤ b ^ α := by
  have hd : HasDerivAt (fun x : ℝ => x ^ α) (powerD α a) a :=
    Real.hasDerivAt_rpow_const (Or.inr hα.le)
  have hc := convexOn_rpow hα.le
  rcases lt_trichotomy a b with h|h|h
  · have hs := hc.le_slope_of_hasDerivAt ha hb h hd
    rw [slope_def_field] at hs
    exact le_sub_iff_add_le'.mp ((le_div_iff₀ (sub_pos.mpr h)).mp hs)
  · simp [h]
  · have hs := hc.slope_le_of_hasDerivAt hb ha h hd
    rw [slope_def_field] at hs
    linarith [(div_le_iff₀ (sub_pos.mpr h)).mp hs]

theorem power_gain (hα : 1 < α) (hb : 0 < b) :
    ∃ C : ℝ, 0 < C ∧ ∀ᶠ u in 𝓝[>] (0 : ℝ),
      b ^ α + powerD α b * u + C*u^2 ≤ (b+u)^α := by
  let D := α * ((α-1) * b ^ (α-1-1))
  have hD : 0 < D := mul_pos (by linarith) (mul_pos (sub_pos.mpr hα)
    (Real.rpow_pos_of_pos hb _))
  have hd : HasDerivAt (powerD α) D b :=
    (Real.hasDerivAt_rpow_const (p := α-1) (Or.inl hb.ne')).const_mul α
  have hl := hd.tendsto_slope_zero_right
  have hh : Tendsto (fun u : ℝ => u/2) (𝓝[>] (0:ℝ)) (𝓝[>] 0) := by
    refine tendsto_nhdsWithin_iff.mpr ⟨?_, ?_⟩
    · simpa using ((continuous_id.div_const (2:ℝ)).continuousWithinAt (s := Ioi (0:ℝ)) (x := 0)).tendsto
    · filter_upwards [self_mem_nhdsWithin] with u hu
      change 0 < u at hu
      exact half_pos hu
  refine ⟨D/8, by positivity, ?_⟩
  filter_upwards [self_mem_nhdsWithin, (hl.comp hh).eventually
    (lt_mem_nhds (show D/2 < D from half_lt_self hD))] with u hu he
  change 0 < u at hu
  change D/2 < (u/2)⁻¹ • (powerD α (b+u/2)-powerD α b) at he
  rw [smul_eq_mul, inv_mul_eq_div, lt_div_iff₀ (half_pos hu)] at he
  have h₁ := power_tangent hα hb.le (show 0 ≤ b+u/2 by positivity)
  have h₂ := power_tangent hα (show 0 ≤ b+u/2 by positivity) (show 0 ≤ b+u by positivity)
  linarith [mul_lt_mul_of_pos_right he (half_pos hu)]


theorem coefficient_exists {C : ℝ} (hα : 1 < α) (ha : 0 < a) (hab : a ≤ b)
    (hℓ : 0 ≤ ℓ) (he : a = b → ℓ = 0) (hC : 0 < C) (hK : 0 < K) :
    ∃ E : ℝ, 0 < E ∧ powerD α a * E ≤ C*K ∧
      powerD α a * E * ℓ ≤ powerD α b - powerD α a := by
  have hd := powerD_pos hα ha
  have hu : ∃ v : ℝ, 0 < v ∧ v ≤ C*K ∧ v*ℓ ≤ powerD α b - powerD α a := by
    rcases hℓ.eq_or_lt with h | h
    · refine ⟨C*K, mul_pos hC hK, le_rfl, ?_⟩
      rw [← h, mul_zero]
      exact sub_nonneg.mpr (mul_le_mul_of_nonneg_left
        (Real.rpow_le_rpow ha.le hab (by linarith)) (by linarith))
    have hd' : powerD α a < powerD α b :=
      mul_lt_mul_of_pos_left (Real.rpow_lt_rpow ha.le
        (hab.lt_of_ne (fun hab' => h.ne' (he hab'))) (by linarith)) (by linarith)
    refine ⟨min (C*K) ((powerD α b - powerD α a) / ℓ),
      lt_min (mul_pos hC hK) (div_pos (sub_pos.mpr hd') h), min_le_left _ _, ?_⟩
    exact (le_div_iff₀ h).mp (min_le_right _ _)
  obtain ⟨v, hv, hv₁, hv₂⟩ := hu
  refine ⟨v / powerD α a, div_pos hv hd, ?_⟩
  rw [mul_div_cancel₀ _ hd.ne']
  exact ⟨hv₁, hv₂⟩


theorem power_compensation (hα : 1 < α) (ha : 0 < a) (hab : a ≤ b)
    (hℓ : 0 ≤ ℓ) (he : a = b → ℓ = 0) (hK : 0 < K) :
    ∃ E : ℝ, 0 < E ∧ ∀ᶠ t in 𝓝[>] (0:ℝ),
      let u := K*t
      let v := E*u*(ℓ+t)
      u + v < a ∧ a ^ α + b ^ α ≤ (a-u-v)^α + (b+u)^α := by
  obtain ⟨C, hC, hg⟩ := power_gain hα (ha.trans_le hab)
  obtain ⟨E, hE, he₁, he₂⟩ := coefficient_exists hα ha hab hℓ he hC hK
  have hk : Tendsto (fun t => K*t) (𝓝[>] (0:ℝ)) (𝓝[>] 0) := by
    refine tendsto_nhdsWithin_iff.mpr ⟨?_, ?_⟩
    · have ht : Tendsto (fun t : ℝ => t) (𝓝[>] (0:ℝ)) (𝓝 0) := nhdsWithin_le_nhds
      simpa using ht.const_mul K
    · filter_upwards [self_mem_nhdsWithin] with t ht
      change 0 < t at ht
      exact mul_pos hK ht
  have hs : Tendsto (fun t => K*t + E*(K*t)*(ℓ+t)) (𝓝[>] (0:ℝ)) (𝓝 0) := by
    have ht : Tendsto (fun t : ℝ => t) (𝓝[>] (0:ℝ)) (𝓝 0) := nhdsWithin_le_nhds
    have hu := ht.const_mul K
    simpa using hu.add ((hu.const_mul E).mul (ht.const_add ℓ))
  refine ⟨E, hE, ?_⟩
  filter_upwards [self_mem_nhdsWithin, hk.eventually hg, hs.eventually (gt_mem_nhds ha)]
    with t ht hgain hsmall
  change 0 < t at ht
  change K*t + E*(K*t)*(ℓ+t) < a at hsmall
  refine ⟨hsmall, ?_⟩
  have htan := power_tangent hα ha.le (show 0 ≤ a-K*t-E*(K*t)*(ℓ+t) by linarith)
  have hc := add_le_add he₂ (mul_le_mul_of_nonneg_right he₁ ht.le)
  linarith [mul_le_mul_of_nonneg_right hc (mul_pos hK ht).le]

end Selection
