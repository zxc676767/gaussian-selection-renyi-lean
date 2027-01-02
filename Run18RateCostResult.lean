import Run18RateCostWeighted
import Run18RateCostCompare

/-! Across every segment above the cutoff u squared, the first-correction residual changes by a vanishing quantity. The endpoints may converge to zero together. -/
noncomputable section
open Real Set Filter
open scoped Topology
namespace Selection

variable {ι : Type*} {F : Filter ι} {b : ι → ℝ} {u h x t y m s : ℝ}

variable {n : ℕ} {p : Fin (n+1) → ℝ} {j : Fin (n+1)}

variable {r g f : ι → ℝ} {N : ι → ℕ}

variable {a ε : ℝ} {l : ℕ}

theorem ratecost18_result (hb : Tendsto b F (𝓝[>] 0))
    (hf : Tendsto f F (𝓝 x)) (hg : Tendsto g F (𝓝 y))
    (hs : ∀ᶠ i in F, (b i)^2 ≤ f i ∧ f i < g i) :
    Tendsto (fun i => ratecost18E (b i) (g i) - ratecost18E (b i) (f i)) F (𝓝 0) := by
  let B (i : ι) (t : ℝ) := t ∈ Ioo (f i) (g i) ∧
    ratecost18E (b i) (g i) - ratecost18E (b i) (f i) =
      (ratecost18H (g i) - ratecost18H (f i)) *
        (ratecost18D (b i) (-log t) / ((-log t)^2+1))
  let T i := Classical.epsilon (B i)
  have he : ∀ᶠ i in F, B i (T i) ∧ g i ≤ y+1 := by
    filter_upwards [(tendsto_nhdsWithin_iff.mp hb).2,hs,
      hg.eventually (gt_mem_nhds (show y < y+1 by linarith)),tailcost18_lt hb (y+1)]
      with i hi h hl hr
    have hp : 0 < b i := hi
    exact ⟨Classical.epsilon_spec (ratecost18_compare hp ((pow_pos hp 2).trans_le h.1)
      h.2 (tailcost18_mem hr hl.le)),hl.le⟩
  have hw : ∀ᶠ i in F, T i ∈ Icc ((b i)^2) (y+1) := by
    filter_upwards [he,hs] with i hi h
    exact ⟨h.1.trans hi.1.1.1.le,hi.1.1.2.le.trans hi.2⟩
  have hd := ratecost18_weighted (g:=fun i => -log (T i)) hb (ratecost18_window hb hw)
  have h := (((ratecost18_h_cont.tendsto y).comp hg).sub
    ((ratecost18_h_cont.tendsto x).comp hf)).mul hd
  rw [mul_zero] at h
  exact h.congr' (he.mono fun i hi => hi.1.2.symm)

end Selection
