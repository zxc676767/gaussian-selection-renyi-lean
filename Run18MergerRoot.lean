import Run18MergerFactor

/-! A real analytic signed coordinate for an arbitrary order of vanishing. -/
noncomputable section
open Real Set Filter
open scoped Topology
namespace Selection

variable {n k l m : ℕ} {α h u d : ℝ}

variable {x y a b : ℝ} {f g q : ℝ → ℝ}

def merger18Root (k : ℕ) (g : ℝ → ℝ) (x : ℝ) := exp (log (g x)/k)

def merger18Q (k : ℕ) (g : ℝ → ℝ) (x : ℝ) := x * merger18Root k g x

theorem merger18_root (hk : 0 < k) (hg : AnalyticAt ℝ g 0) (hp : 0 < g 0) :
    AnalyticAt ℝ (merger18Root k g) 0 := by
  have hk' : (0:ℝ) < k := by exact_mod_cast hk
  exact analyticAt_rexp.comp (((twininverse18_log hp).comp hg).div analyticAt_const hk'.ne')

theorem merger18_pow (hk : 0 < k) (hx : 0 < g x) :
    (merger18Q k g x)^k = x^k*g x := by
  have hk' : (0:ℝ) < k := by exact_mod_cast hk
  rw [merger18Q,merger18Root,mul_pow,← Real.exp_nat_mul,
    mul_div_cancel₀ _ hk'.ne',exp_log hx]

theorem merger18_coordinate (hf : AnalyticAt ℝ f 0) (h₀ : f 0 = 0)
    (hp : ∀ x > 0, 0 < f x) :
    ∃ q : ℝ → ℝ, AnalyticAt ℝ q 0 ∧ q 0 = 0 ∧ 0 < deriv q 0 ∧
      (∀ x, 0 < q x ↔ 0 < x) ∧ (∀ x, q x < 0 ↔ x < 0) ∧
      ∃ k : ℕ, ∀ᶠ x in 𝓝 (0:ℝ), f x = (q x)^k := by
  obtain ⟨k,hk,g,hg,hg₀,he⟩ := merger18_factor hf h₀ hp
  have hr := merger18_root hk hg hg₀
  have hu (x : ℝ) : 0 < merger18Root k g x := exp_pos _
  refine ⟨merger18Q k g,analyticAt_id.mul hr,zero_mul _,?_,?_,?_,k,?_⟩
  · have hd := (hasDerivAt_id' (0:ℝ)).mul hr.differentiableAt.hasDerivAt
    rw [show deriv (merger18Q k g) 0 = _ from hd.deriv,one_mul,zero_mul,add_zero]
    exact hu 0
  · intro x
    exact mul_pos_iff_of_pos_right (hu x)
  · intro x
    constructor
    · exact fun h => lt_of_not_ge (fun hx => (not_le.mpr h) (mul_nonneg hx (hu x).le))
    exact fun h => mul_neg_of_neg_of_pos h (hu x)
  filter_upwards [he,hg.continuousAt.eventually (Ioi_mem_nhds hg₀)] with x hx hx'
  exact hx.trans (merger18_pow hk hx').symm

end Selection
