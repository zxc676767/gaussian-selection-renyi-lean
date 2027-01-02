import Run18StarPowerWindow
import Run18StarPowerHolder
import Run18StarPowerSum

/-! The binary approximation in Theorem 29, uniformly in the feasible
law. All labels after the first are included, even if their mass is
zero. The right side records the dependence on dimension explicitly. -/
noncomputable section
open Real Set Filter MeasureTheory ProbabilityTheory
open scoped Topology
namespace Selection

variable {n : ℕ} {p : Fin n → ℝ} {j : Fin n} {x z : ℝ}

variable {ι : Type*} {F : Filter ι} {b f : ι → ℝ} {m : ℝ}

theorem star18_binary (hp : 0 < m) (hb : Tendsto b F (𝓝[>] 0))
    (hm : Tendsto (fun i => centerlaw18M (b i) (f i)) F (𝓝 m)) :
    ∀ᶠ i in F, ∀ (d : ℕ) (p : Fin (d+1) → ℝ), Law p → entropy (1+b i) p = f i →
      (∀ k, p k ≤ p 0) →
      (∑ k : Fin d, √2 * bin18G (p k.succ)) - gaussianWidth p ∈
        Icc 0 (7 * ((d:ℝ)+1)^2 * (m+1)^((5:ℝ)/4) * centerlaw18R (b i)^((5:ℝ)/4)) := by
  have hz : Tendsto (fun i => (m+1)*centerlaw18R (b i)) F (𝓝 0) := by
    simpa only [mul_zero] using (centerlaw18_zero hb).const_mul (m+1)
  filter_upwards [star18_window hp hb hm,hz.eventually (gt_mem_nhds (gaussianPhi_pos (-1)))]
    with i hi hl
  intro d p hu hv hj
  have hr := centerlaw18_radius (b i)
  have hx := hi _ p 0 hu hv hj
  have ht : (m+1)*centerlaw18R (b i) < 1 := hl.trans (gaussianPhi_lt_one _)
  have h0 : 0 < p 0 := by linarith only [hx,ht]
  rw [←star18_succ hu]
  refine ⟨sub_nonneg.mpr (star18_upper hu h0),?_⟩
  have he := star18_holder hu (mul_pos (by positivity) hr) hl.le hx (star18_pairs_le p 0)
  rw [Real.mul_rpow (by positivity : 0 ≤ m+1) hr.le,Nat.cast_add,Nat.cast_one,←mul_assoc] at he
  exact he

end Selection
