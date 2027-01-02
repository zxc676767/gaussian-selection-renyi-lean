import Run18TailCorrectOverlap

/-! The overlap estimate holds simultaneously throughout the
entropy fiber up to an exponential dimension bound. -/
noncomputable section
open Real Set Filter
open scoped Topology
namespace Selection

variable {ι : Type*} {F : Filter ι} {b : ι → ℝ} {u h x t y m s : ℝ}

variable {n : ℕ} {p : Fin (n+1) → ℝ} {j : Fin (n+1)}

variable {r g f : ι → ℝ} {N : ι → ℕ}

variable {P : ∀ i, Fin (N i+1) → ℝ} {J : ∀ i, Fin (N i+1)}

theorem tailcorr18_overlap_uniform {a ε : ℝ} (hp : 0 < m)
    (hb : Tendsto b F (𝓝[>] 0))
    (hm : Tendsto (fun i => centerlaw18M (b i) (f i)) F (𝓝 m))
    (ha : a < 1/6) (q : ℕ) (he : 0 < ε) :
    ∀ᶠ i in F, ∀ (n : ℕ) [NeZero n] (p : Fin n → ℝ) (j : Fin n),
      (n:ℝ) ≤ exp (a*centerlaw18K (b i)) → Law p →
      entropy (1+b i) p = f i → (∀ k, p k ≤ p j) →
      |(centerlaw18K (b i))^q * ((√(centerlaw18K (b i)))^3 *
        ((star18Cost p j - gaussianWidth p) / centerlaw18R (b i)))| < ε := by
  have hh := star18_decay_uniform hp hb hm
    (show 2*a+1 < 4/3 by linarith only [ha]) (q+2) he
  have ht := (tailcorr18_sqrt hb).abs
  rw [abs_zero] at ht
  filter_upwards [hh,ht.eventually (gt_mem_nhds zero_lt_one),
    (centerlaw18_escape hb).eventually (eventually_gt_atTop 0)] with i hi hs hk
  intro n inst p j hn hu hv hj
  have hl := hi n p j hn hu hv hj
  rw [Real.rpow_one] at hl
  rw [←tailcorr18_convert hk,abs_mul]
  exact (mul_le_of_le_one_right (abs_nonneg _) hs.le).trans_lt hl

end Selection
