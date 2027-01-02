import Run18TwinInverseResult

/-! Factorization at a real analytic zero with a positive right germ. -/
noncomputable section
open Real Set Filter
open scoped Topology
namespace Selection

variable {n k l m : ℕ} {α h u d : ℝ}

variable {x y a b : ℝ} {f g q : ℝ → ℝ}

theorem merger18_small {P : ℝ → Prop} (he : ∀ᶠ x in 𝓝 (0:ℝ), P x) :
    ∃ x > 0, P x := by
  have hp : ∀ᶠ x in 𝓝[>] (0:ℝ), 0 < x := self_mem_nhdsWithin
  exact (hp.and (he.filter_mono nhdsWithin_le_nhds)).exists

theorem merger18_factor (hf : AnalyticAt ℝ f 0) (h₀ : f 0 = 0)
    (hp : ∀ x > 0, 0 < f x) :
    ∃ k : ℕ, 0 < k ∧ ∃ g : ℝ → ℝ, AnalyticAt ℝ g 0 ∧ 0 < g 0 ∧
      ∀ᶠ x in 𝓝 (0:ℝ), f x = x^k*g x := by
  have hn : ¬∀ᶠ x in 𝓝 (0:ℝ), f x = 0 := by
    intro he
    obtain ⟨x,hx,he'⟩ := merger18_small he
    exact (hp x hx).ne' he'
  obtain ⟨k,g,hg,hne,he⟩ := hf.exists_eventuallyEq_pow_smul_nonzero_iff.mpr hn
  simp only [sub_zero,smul_eq_mul] at he
  have hk : 0 < k := by
    by_contra! hz
    have hh := he.self_of_nhds
    rw [show k = 0 by omega,pow_zero,one_mul,h₀] at hh
    exact hne hh.symm
  refine ⟨k,hk,g,hg,?_,he⟩
  by_contra! hle
  obtain ⟨x,hx,he',hg'⟩ := merger18_small
    (he.and (hg.continuousAt.eventually (Iio_mem_nhds (hle.lt_of_ne hne))))
  exact (not_le.mpr (hp x hx)) (he'.trans_le (mul_nonpos_of_nonneg_of_nonpos
    (pow_nonneg hx.le _) (mem_Iio.mp hg').le))

end Selection
