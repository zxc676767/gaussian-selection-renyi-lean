import Run18QuotaPair
import Orbit12Profile

/-! An exact entropy budget at every order above one. -/
noncomputable section
open MeasureTheory ProbabilityTheory Real Set Filter
open scoped Topology
namespace Selection


variable {n : ℕ} {p : Fin n → ℝ} {i j : Fin n} {u a : ℝ}

theorem quota18_budget (hp : Law p) (hij : i ≠ j) (hu : u ∈ Ioo (0:ℝ) (1/2))
    (ha : 1 < a) :
    entropy a p ≤ entropy a (quota18Vec i j u) ↔ u^a+(1-u)^a ≤ ∑ k, (p k)^a := by
  have hv := quota18_vec_law i j (show u ∈ Icc (0:ℝ) 1 from ⟨hu.1.le, by linarith only [hu.2]⟩)
  unfold entropy
  rw [div_le_iff_of_neg (sub_neg.mpr ha),div_mul_cancel₀ _ (sub_neg.mpr ha).ne,
    Real.log_le_log_iff (power_sum_pos hv a) (power_sum_pos hp a),
    quota18_pair_sum hij u (f := fun t => t^a) (Real.zero_rpow (zero_lt_one.trans ha).ne')]

theorem quota18_capture [NeZero n] (hp : Law p) (hij : i ≠ j)
    (hu : u ∈ Ioo (0:ℝ) (1/2)) (ha : 1 < a) (he : u^a+(1-u)^a ≤ ∑ k, (p k)^a) :
    ∃ q : Fin n → ℝ, Orbit11Opt true a (entropy a (quota18Vec i j u)) q ∧
      gaussianWidth p ≤ gaussianWidth q ∧ u^a+(1-u)^a ≤ ∑ k, (q k)^a := by
  have hv := quota18_vec_law i j (show u ∈ Icc (0:ℝ) 1 from ⟨hu.1.le, by linarith only [hu.2]⟩)
  have hh := show entropy a (quota18Vec i j u) ∈ Icc 0 (log n) from
    ⟨entropy_nonneg hv ha, entropy_le_log hv ha⟩
  obtain ⟨q,hq⟩ := orbit12_achieved true ha hh
  have hm := ((gaussian_cap ha hh hq.1).mpr ⟨hq.2.1,by simpa only [if_true] using hq.2.2⟩).2
  exact ⟨q,hq,isMaxOn_iff.mp hm p ⟨hp,(quota18_budget hp hij hu ha).mpr he⟩,
    (quota18_budget hq.1 hij hu ha).mp hq.2.1.le⟩

end Selection
