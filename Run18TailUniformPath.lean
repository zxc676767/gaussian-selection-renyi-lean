import Run18TailUniformClosed

/-! Passing to a moving argument, and then to any fixed finite sum.
The limiting vector need not have full support. -/
noncomputable section
open Real Set Filter
open scoped Topology
namespace Selection

variable {ι : Type*} {F : Filter ι} {b : ι → ℝ} {u h x t y M a ε : ℝ}

variable {g : ι → ℝ} {n : ℕ} {p : Fin n → ℝ} {Y : ι → Fin n → ℝ}

theorem tailunif18_path (hb : Tendsto b F (𝓝[>] 0))
    (hg : Tendsto g F (𝓝 x)) (hp : ∀ᶠ i in F, 0 ≤ g i) :
    Tendsto (fun i => tailcost18U (b i) (g i)) F (𝓝 (tailtay18C * shiftpair18F x)) := by
  have he : Tendsto (fun i => tailcost18J (b i) (g i)) F (𝓝 0) := by
    apply Metric.tendsto_nhds.mpr
    intro ε hε
    filter_upwards [hp,hg.eventually (gt_mem_nhds (show x < x+1 by linarith)),
      tailunif18_closed hb (x+1) hε] with i hi hh ht
    rw [Real.dist_eq,sub_zero]
    exact ht _ ⟨hi,le_of_lt hh⟩
  have hs := he.add (((shiftpair18_continuous.tendsto x).comp hg).const_mul tailtay18C)
  simpa only [tailcost18J,Function.comp_apply,sub_add_cancel,zero_add] using hs

theorem tailunif18_sum (hb : Tendsto b F (𝓝[>] 0))
    (hy : Tendsto Y F (𝓝 p)) (hp : ∀ᶠ i in F, ∀ k, 0 ≤ Y i k) :
    Tendsto (fun i => ∑ k, tailcost18U (b i) (Y i k)) F
      (𝓝 (tailtay18C * ∑ k, shiftpair18F (p k))) := by
  rw [Finset.mul_sum]
  refine tendsto_finset_sum _ fun k _ => ?_
  exact tailunif18_path hb ((tendsto_pi_nhds.mp hy) k) (hp.mono fun _ hi => hi k)

end Selection
