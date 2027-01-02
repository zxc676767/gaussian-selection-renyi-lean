import Run18ThinPriceCompare

/-! A uniform lower bound on every active price gap using the largest price among the followers. -/
noncomputable section
open Real Set Filter MeasureTheory ProbabilityTheory
open scoped Topology
namespace Selection

variable {n : ℕ} {p c : Fin n → ℝ} {i j k : Fin n} {L t z x s : ℝ}

theorem thinprice18_gap [NeZero n] (hp : Law p) (hz : 0 < z)
    (hc : pickMass (gaussianSpace n) (rule p (fun i v => v i) c) = p)
    (hs : ∀ i ∈ star18Set p j, p i ≤ x)
    (he : x + ((star18Set p j).card : ℝ) * exp (-((√2*z)^2)/3) < gaussianPhi (-z)) :
    ∀ k ∈ star18Set p j, √2*z ≤ c j - c k := by
  intro k hk
  obtain ⟨i,hi,hm⟩ := Finset.exists_max_image (star18Set p j) c ⟨k,hk⟩
  apply le_trans _ (sub_le_sub_left (hm k hk) (c j))
  by_contra! hg
  have hh := thinprice18_compare hp hi (by positivity) hg.le hm hc
  rw [← mul_neg,star18_cdf (Finset.mem_erase.mp hi).1.symm] at hh
  apply not_le_of_gt he
  apply hh.trans
  exact add_le_add (hs i hi) (mul_le_mul_of_nonneg_right
    (Nat.cast_le.mpr (Nat.sub_le _ 1)) (exp_pos _).le)

end Selection
