import Run18StarPowerProbability
import Run18TailMassWindow

/-! One common cutoff works for all finite dimensions. The explicit
dimension dependence is kept in the inequality. -/
noncomputable section
open Real Set Filter MeasureTheory ProbabilityTheory
open scoped Topology
namespace Selection

variable {n : ℕ} {p : Fin n → ℝ} {j : Fin n} {x z : ℝ}

variable {ι : Type*} {F : Filter ι} {b f : ι → ℝ} {m : ℝ}

theorem star18_window (hp : 0 < m) (hb : Tendsto b F (𝓝[>] 0))
    (hm : Tendsto (fun i => centerlaw18M (b i) (f i)) F (𝓝 m)) :
    ∀ᶠ i in F, ∀ (n : ℕ) (p : Fin n → ℝ) (j : Fin n), Law p →
      entropy (1+b i) p = f i → (∀ k, p k ≤ p j) →
      1-p j ≤ (m+1) * centerlaw18R (b i) := by
  have hh : Tendsto (fun i => 1-f i ^ b i) F (𝓝 centerlaw18L) :=
    (centerlaw18_power_h hp hb hm).const_sub 1
  filter_upwards [(tendsto_nhdsWithin_iff.mp hb).2,hh.eventually (lt_mem_nhds centerlaw18_pos),
    (tailmass18_ceiling hp hb hm).eventually (gt_mem_nhds (lt_add_one m))]
    with i hi hs he
  intro n p j hu hv hj
  exact (div_le_iff₀ (centerlaw18_radius _)).mp
    ((tailmass18_right hu hi hv hj (centerlaw18_radius _) hs).trans he.le)

theorem star18_critical (hp : 0 < m) (hb : Tendsto b F (𝓝[>] 0))
    (hm : Tendsto (fun i => centerlaw18M (b i) (f i)) F (𝓝 m)) :
    ∀ᶠ i in F, ∀ (n : ℕ) [NeZero n] (p : Fin n → ℝ) (j : Fin n), Law p →
      entropy (1+b i) p = f i → (∀ k, p k ≤ p j) →
      (star18Cost p j - gaussianWidth p)^6 ≤
        52488 * (n:ℝ)^12 * ((m+1)*centerlaw18R (b i))^8 * centerlaw18K (b i) := by
  have hz : Tendsto (fun i => (m+1)*centerlaw18R (b i)) F (𝓝 0) := by
    simpa only [mul_zero] using (centerlaw18_zero hb).const_mul (m+1)
  filter_upwards [star18_window hp hb hm,hz.eventually (gt_mem_nhds (gaussianPhi_pos (-1)))]
    with i hi hl
  intro n inst p j hu hv hj
  have hr := centerlaw18_radius (b i)
  have ha : 1 ≤ m+1 := by linarith
  have hq : -log ((m+1)*centerlaw18R (b i)) ≤ centerlaw18K (b i) := by
    rw [Real.log_mul (by positivity) hr.ne',centerlaw18R,log_exp]
    linarith only [log_nonneg ha]
  exact (star18_dim hu (mul_pos (by positivity) hr) hl.le (hi n p j hu hv hj)).trans
    (mul_le_mul_of_nonneg_left hq (by positivity))

end Selection
