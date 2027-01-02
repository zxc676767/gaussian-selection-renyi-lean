import Run18LowBandPair
import GaussianSlope

/-! Estimates from the leader's score and the log odds. -/
noncomputable section
open SharpGap MeasureTheory ProbabilityTheory Real Set Filter
open scoped Topology
namespace Selection


variable {n : ℕ} {p v : Fin n → ℝ} {i j : Fin n} {a h x u : ℝ}

theorem PriceSolution.lowband18_gap (hs : PriceSolution a h p v) (ha : 1 < a)
    (hj : 0 < p j) (hli : p j < p i) :
    (v i-v j)^2 ≤ 4*log (p i/p j) ∧ (v i-v j)/2 ≤ gaussianM p v (-v j) := by
  have hi := hj.trans hli
  have he := hs.ordered ha hj hli
  have hu := (hs.rank_rate hi he.le).1
  rw [secRate,if_neg he.ne,← hs.mass i hi,← hs.mass j hj,le_div_iff₀ (sub_pos.mpr he)] at hu
  refine ⟨by linarith only [hu],?_⟩
  simpa only [gaussianM,neg_neg] using gaussianJ_slope hs.law hi v (v j)

theorem lowband18_radius {k U : ℝ} (hx : 0 ≤ x) (h : x^2 ≤ 4*k) (hu : k ≤ U) :
    x/√2 ≤ √(2*U) ∧ x ≤ 2*√k := by
  have hk : 0 ≤ k := by linarith only [h,sq_nonneg x]
  have hz := hk.trans hu
  constructor
  · rw [le_sqrt (by positivity) (by positivity),div_pow,sq_sqrt (by norm_num)]
    linarith only [h,hu]
  rw [← div_le_iff₀' (show (0:ℝ) < 2 by norm_num),le_sqrt (by positivity) hk]
  linarith only [h]

end Selection
