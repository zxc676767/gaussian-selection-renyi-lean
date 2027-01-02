import Run18ThresholdBase
import Mathlib.Analysis.Calculus.Deriv.Slope
import Mathlib.Analysis.Convex.Slope

/-! For the upper estimate, compare with a fixed point on the left. -/
noncomputable section
open Real Set Filter
open scoped Topology
namespace Selection


variable {ι : Type*} {l : Filter ι} {f : ℝ → ℝ} {g : ι → ℝ → ℝ}
  {d : ι → ℝ} {c : ℝ}

theorem facelimit18_upper (hf : HasDerivAt f c 0)
    (hg : ∀ r, Tendsto (fun i => g i r) l (𝓝 (f r)))
    (hc : ∀ᶠ i in l, ConcaveOn ℝ univ (g i) ∧ 0 < d i)
    (hd : Tendsto d l (𝓝 0)) (hy : Tendsto (fun i => g i (-d i)) l (𝓝 (f 0)))
    {a : ℝ} (ha : c < a) :
    ∀ᶠ i in l, (g i 0 - g i (-d i))/d i < a := by
  have hr : Tendsto (fun r : ℝ => (f r - f 0)/r) (𝓝[<] 0) (𝓝 c) := by
    simpa only [zero_add,smul_eq_mul,div_eq_inv_mul] using hf.tendsto_slope_zero_left
  have hm : ∀ᶠ r : ℝ in 𝓝[<] 0, r < 0 := self_mem_nhdsWithin
  obtain ⟨r,h0,h1⟩ := (hm.and (hr.eventually (gt_mem_nhds ha))).exists
  have hd' := hd.neg
  rw [neg_zero] at hd'
  have ht := (hy.sub (hg r)).div (hd'.sub_const r) (sub_ne_zero.mpr h0.ne')
  rw [zero_sub,div_neg,← neg_div,neg_sub] at ht
  filter_upwards [hc,hd'.eventually (lt_mem_nhds h0),ht.eventually (gt_mem_nhds h1)]
    with i hi hi' ht'
  have h := hi.1.slope_anti_adjacent (mem_univ _) (mem_univ _)
    (show r < -d i from hi') (neg_lt_zero.mpr hi.2)
  rw [zero_sub,neg_neg] at h
  exact lt_of_le_of_lt h ht'

end Selection
