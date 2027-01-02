import Run18OrderPeakBase

/-! Strict convexity at the midpoint rules out equality for any different law with at least the prescribed leading mass. -/
noncomputable section
open Real Set Filter
open scoped Topology
namespace Selection

variable {n k l : ℕ} {p q : Fin n → ℝ} {a b c d x y u v s t h z w : ℝ}
variable {ι : Type*} {F : Filter ι} {f g : ι → ℝ}

variable [NeZero n]

theorem ordpeak18_strict (ha : 1 < a) (hp : Law p) (hq : Law q)
    (hb : ordpeak18Flat q b) (he : entropy a p = entropy a q) (hne : p ≠ q) :
    p 0 < q 0 := by
  by_contra! ht
  have hc := orbit12_strict_power n ha
  have hf : (0:ℝ) < 1/2 := by norm_num
  have hs : (1:ℝ)/2+1/2 = 1 := by norm_num
  let r := (1/2:ℝ) • p + (1/2:ℝ) • q
  have hr : Law r := hc.1 hp hq hf.le hf.le hs
  have hl : q 0 ≤ r 0 := by
    simp only [r,Pi.add_apply,Pi.smul_apply,smul_eq_mul]
    linarith only [ht]
  have hw := ordpeak18_weak ha hr hq hb hl
  have hm := hc.2 hp hq hne hf hf hs
  change (∑ i, (r i)^a) < (1/2:ℝ) • (∑ i, (p i)^a) + (1/2:ℝ) • (∑ i, (q i)^a) at hm
  simp only [smul_eq_mul] at hm
  linarith only [hw,hm,(orbit12_power ha hq hp).mp he.ge]

end Selection
