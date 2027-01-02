import Run18TailUniformIncrement
import Run18TailCostResult

/-! Uniform convergence on every bounded closed interval of
nonnegative tail masses. The interval can touch the zero face. -/
noncomputable section
open Real Set Filter
open scoped Topology
namespace Selection

variable {ι : Type*} {F : Filter ι} {b : ι → ℝ} {u h x t y M a ε : ℝ}

theorem tailunif18_closed (hb : Tendsto b F (𝓝[>] 0)) (M : ℝ) (he : 0 < ε) :
    ∀ᶠ i in F, ∀ y ∈ Icc (0:ℝ) M, |tailcost18J (b i) y| < ε := by
  obtain ⟨δ,hδ,hh⟩ := tailcost18_near hb (half_pos he)
  rcases le_total δ M with hm|hm
  · have hp := hδ.trans_le hm
    have ht : 0 < (ε/2)/M := div_pos (half_pos he) hp
    filter_upwards [(tendsto_nhdsWithin_iff.mp hb).2,hh,tailcost18_lt hb M,
      tailunif18_deriv hb hδ hm ht] with i hi hs hx hd
    intro y hy
    rcases lt_or_ge δ y with hl|hl
    · apply lt_of_le_of_lt (tailunif18_increment hi hδ hl hy.2 hx ht hd)
      rw [div_mul_cancel₀ _ hp.ne']
      linarith only [hs δ ⟨hδ.le,le_rfl⟩]
    exact (hs y ⟨hy.1,hl⟩).trans (half_lt_self he)
  filter_upwards [hh] with i hi
  intro y hy
  exact (hi y ⟨hy.1,hy.2.trans hm⟩).trans (half_lt_self he)

theorem tailunif18_uniform (hb : Tendsto b F (𝓝[>] 0)) (M : ℝ) :
    TendstoUniformlyOn (fun i => tailcost18U (b i))
      (fun y => tailtay18C * shiftpair18F y) F (Icc 0 M) := by
  rw [Metric.tendstoUniformlyOn_iff]
  intro ε he
  filter_upwards [tailunif18_closed hb M he] with i hi
  intro y hy
  rw [dist_comm,Real.dist_eq]
  exact hi y hy

end Selection
