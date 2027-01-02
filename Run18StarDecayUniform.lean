import Run18StarDecayAlgebra

/-! After dividing by any strictly smaller exponential scale, even
an arbitrary fixed polynomial weight is harmless. -/
noncomputable section
open Real Set Filter
open scoped Topology
namespace Selection

variable {n : ℕ} {k a r u d : ℝ}

theorem star18_decay_limit (ha : 2*a+r < 4/3) (q : ℕ) (u : ℝ) :
    Tendsto (fun k : ℝ => 52488*u^8 *
      (k^(q*6+1) * exp (-star18Margin a r*k))) atTop (𝓝 0) := by
  have h : 0 < star18Margin a r := by unfold star18Margin; linarith
  have ht := tendsto_rpow_mul_exp_neg_mul_atTop_nhds_zero
    (↑(q*6+1 : ℕ)) (star18Margin a r) h
  simpa only [Real.rpow_natCast,mul_zero] using ht.const_mul (52488*u^8)

variable {ι : Type*} {F : Filter ι} {b f : ι → ℝ} {m : ℝ}

theorem star18_decay_uniform (hp : 0 < m) (hb : Tendsto b F (𝓝[>] 0))
    (hm : Tendsto (fun i => centerlaw18M (b i) (f i)) F (𝓝 m))
    (ha : 2*a+r < 4/3) (q : ℕ) {ε : ℝ} (hε : 0 < ε) :
    ∀ᶠ i in F, ∀ (n : ℕ) [NeZero n] (p : Fin n → ℝ) (j : Fin n),
      (n:ℝ) ≤ exp (a*centerlaw18K (b i)) → Law p →
      entropy (1+b i) p = f i → (∀ k, p k ≤ p j) →
      |centerlaw18K (b i)^q * (star18Cost p j - gaussianWidth p) /
        centerlaw18R (b i)^r| < ε := by
  have ht := (star18_decay_limit ha q (m+1)).comp (centerlaw18_escape hb)
  filter_upwards [star18_critical hp hb hm,(centerlaw18_escape hb).eventually
    (eventually_ge_atTop 0),ht.eventually (gt_mem_nhds (pow_pos hε 6))] with i hi hk hs
  intro n inst p j hn hu hv hj
  have he := star18_decay_bound hk hn r q (hi n p j hu hv hj)
  apply lt_of_not_ge
  intro hh
  have h1 := pow_le_pow_left₀ hε.le hh 6
  rw [Even.pow_abs (by decide : Even 6)] at h1
  exact (not_le.mpr hs) (h1.trans he)

end Selection
