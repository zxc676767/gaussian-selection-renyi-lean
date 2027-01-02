import Run18TailChargeIdentity
import Run18StarPowerWindow

/-! A dimension-free bound on the excess charge normalized by
the product of the order increment and the critical radius. -/
noncomputable section
open Real Set Filter
open scoped Topology
namespace Selection

variable {ι : Type*} {F : Filter ι} {b : ι → ℝ} {u h x t y m s : ℝ}

variable {n : ℕ} {p : Fin (n+1) → ℝ} {j : Fin (n+1)}

variable {r g f : ι → ℝ} {N : ι → ℕ}

variable {P : ∀ i, Fin (N i+1) → ℝ} {J : ∀ i, Fin (N i+1)}

theorem tailcorr18_bound (hp : Law p) (hu : 0 < u) (hv : u ≤ 1)
    (he : entropy (1+u) p = h) (ht : 1-p j ≤ s*centerlaw18R u) :
    |tailcharge18E p j u h / (u*centerlaw18R u)| ≤ s^2 := by
  have hr := centerlaw18_radius u
  have hm := pow_le_pow_left₀ (sub_nonneg.mpr (law_le_one hp j)) ht 2
  obtain ⟨hl,hh⟩ := tailcharge18_error hp hu hv he j
  rw [abs_of_nonneg (div_nonneg hl (mul_pos hu hr).le),div_le_iff₀ (mul_pos hu hr)]
  refine hh.trans ?_
  rw [div_le_iff₀ hr]
  linarith only [mul_le_mul_of_nonneg_left hm hu.le]

theorem tailcorr18_window (hp : 0 < m) (hb : Tendsto b F (𝓝[>] 0))
    (hm : Tendsto (fun i => centerlaw18M (b i) (f i)) F (𝓝 m)) :
    ∀ᶠ i in F, ∀ (n : ℕ) (p : Fin (n+1) → ℝ) (j : Fin (n+1)),
      Law p → entropy (1+b i) p = f i → (∀ k, p k ≤ p j) →
      |tailcharge18E p j (b i) (f i) / (b i*centerlaw18R (b i))| ≤ (m+1)^2 := by
  obtain ⟨hu,hv⟩ := tendsto_nhdsWithin_iff.mp hb
  filter_upwards [hv,hu.eventually (gt_mem_nhds zero_lt_one),star18_window hp hb hm]
    with i hi hh hs
  intro n p j ha he hj
  exact tailcorr18_bound ha hi hh.le he (hs _ p j ha he hj)

end Selection
