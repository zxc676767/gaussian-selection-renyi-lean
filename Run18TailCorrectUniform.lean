import Run18TailCorrectWindow
import Run18TailCorrectFactor

/-! Simultaneous smallness of the multiplied entropy error, with
no restriction on the growth of the dimension. -/
noncomputable section
open Real Set Filter
open scoped Topology
namespace Selection

variable {ι : Type*} {F : Filter ι} {b : ι → ℝ} {u h x t y m s : ℝ}

variable {n : ℕ} {p : Fin (n+1) → ℝ} {j : Fin (n+1)}

variable {r g f : ι → ℝ} {N : ι → ℕ}

variable {P : ∀ i, Fin (N i+1) → ℝ} {J : ∀ i, Fin (N i+1)}

theorem tailcorr18_uniform {ε : ℝ} (hp : 0 < m) (hb : Tendsto b F (𝓝[>] 0))
    (hm : Tendsto (fun i => centerlaw18M (b i) (f i)) F (𝓝 m))
    (q : ℕ) (he : 0 < ε) :
    ∀ᶠ i in F, ∀ (n : ℕ) (p : Fin (n+1) → ℝ) (j : Fin (n+1)),
      Law p → entropy (1+b i) p = f i → (∀ k, p k ≤ p j) →
      |(centerlaw18K (b i))^q * tailcorr18C (b i) (tailcharge18E p j (b i) (f i))| < ε := by
  have ht := (tailcorr18_weight hb q).abs.mul_const ((m+1)^2)
  rw [abs_zero,zero_mul] at ht
  filter_upwards [tailcorr18_window hp hb hm,(tendsto_nhdsWithin_iff.mp hb).2,
    (centerlaw18_escape hb).eventually (eventually_gt_atTop 0),
    ht.eventually (gt_mem_nhds he)] with i hi hu hk hh
  intro n p j ha hv hj
  rw [tailcorr18_factor hu hk,abs_mul]
  exact (mul_le_mul_of_nonneg_left (hi n p j ha hv hj) (abs_nonneg _)).trans_lt hh

end Selection
