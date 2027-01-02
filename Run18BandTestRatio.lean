import Run18LowBandInterval
import Run18BandTestGrowth
import NearExtremaSplit

/-! Exact conversion between the normalized score and the splitting
coefficient. -/
noncomputable section
open Real Set Filter
open scoped Topology
namespace Selection


variable {n : ℕ} {p v : Fin n → ℝ} {i j k : Fin n} {a h x u T η : ℝ}

theorem PriceSolution.bandtest18_ratio (hs : PriceSolution a h p v) (ha : 1 < a)
    (hf : AffinePricing (gaussianJ p v) p v (a-1) T η)
    (hj : 0 < p j) (hl : p j < p i) :
    lowband18Ratio p v i j =
      min12J ((a-1)*log (p i/p j)) * nearRatio p v a T (p j) := by
  have hi := hj.trans hl
  have hk := log_pos ((one_lt_div hj).mpr hl)
  have he : v i-v j = T*((p i)^(a-1)-(p j)^(a-1)) := by
    rw [(hf.price i hi).2.2,(hf.price j hj).2.2]
    ring
  rw [lowband18Ratio,hs.near_ratio_eq hf hj,rpow_sub_one hj.ne',gaussianM,neg_neg,
    ← hs.mass j hj,he,← bandtest18_exp (sub_pos.mpr ha) hj hi hl]
  field_simp [hj.ne',hk.ne']
  ring

theorem bandtest18_positive {y : ℝ} (hy : 0 < y) : 0 < min12J y :=
  div_pos (sub_pos.mpr (one_lt_exp_iff.mpr hy)) hy

end Selection
