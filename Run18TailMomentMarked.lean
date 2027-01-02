import Run18TailMomentEntropy

/-! Return to the original probability law, with its first entry
chosen to be a largest atom. -/
noncomputable section
open Real Set Filter
open scoped Topology
namespace Selection

variable {n : ℕ} {q : Fin n → ℝ} {u x h w r m v : ℝ}

variable {ι : Type*} {F : Filter ι} {b f X W : ι → ℝ}

variable {N : ι → ℕ} {Q : ∀ i, Fin (N i) → ℝ}

variable {P : ∀ i, Fin (N i+1) → ℝ}

theorem tailmoment18_marked (hp : 0 < m) (hb : Tendsto b F (𝓝[>] 0))
    (hm : Tendsto (fun i => centerlaw18M (b i) (f i)) F (𝓝 m))
    (hv : ∀ᶠ i in F, Law (P i) ∧ entropy (1+b i) (P i) = f i ∧ ∀ k, P i k ≤ P i 0) :
    ∀ᶠ i in F, Law (recovertail18Q (P i)) ∧
      TailMoment18 (b i) (f i) (1-P i 0) (tailmoment18K (b i) (recovertail18Q (P i))) := by
  filter_upwards [hv,centerlaw18_domain hp hb hm,(tendsto_nhdsWithin_iff.mp hb).2]
    with i hi hd hu
  have hx := recovertail18_half hi.1 hd.1 hi.2.1 hd.2.1 hi.2.2
  have hq := recovertail18_conditional hi.1 hx.1
  refine ⟨hq,tailmoment18_data hq hu hx ?_⟩
  rw [recovertail18_decode hx.1,hi.2.1]

theorem tailmoment18_law (hp : 0 < m) (hb : Tendsto b F (𝓝[>] 0))
    (hm : Tendsto (fun i => centerlaw18M (b i) (f i)) F (𝓝 m))
    (hv : ∀ᶠ i in F, Law (P i) ∧ entropy (1+b i) (P i) = f i ∧ ∀ k, P i k ≤ P i 0)
    {z : ℝ} (hz : 0 ≤ z) :
    Tendsto (fun i => b i*entropy (1+b i) (recovertail18Q (P i))) F (𝓝 z) ↔
      Tendsto (fun i => (1-P i 0)/centerlaw18R (b i)) F
        (𝓝 (tailmoment18Mass m (exp (-z)))) := by
  have hs := tailmoment18_marked hp hb hm hv
  have hq : ∀ᶠ i in F, Law (recovertail18Q (P i)) := hs.mono fun _ hi => hi.1
  refine (tailmoment18_log (Q := fun i => recovertail18Q (P i)) hb hq z).trans ?_
  exact tailmoment18_iff hp hb hm (hs.mono fun _ hi => hi.2)
    (exp_le_one_iff.mpr (neg_nonpos.mpr hz))

theorem tailmoment18_preserve (hp : 0 < m) (hb : Tendsto b F (𝓝[>] 0))
    (hm : Tendsto (fun i => centerlaw18M (b i) (f i)) F (𝓝 m))
    (hv : ∀ᶠ i in F, Law (P i) ∧ entropy (1+b i) (P i) = f i ∧ ∀ k, P i k ≤ P i 0) :
    Tendsto (fun i => b i*entropy (1+b i) (recovertail18Q (P i))) F (𝓝 0) ↔
      Tendsto (fun i => (1-P i 0)/centerlaw18R (b i)) F (𝓝 m) := by
  simpa only [neg_zero,exp_zero,tailmoment18_one] using tailmoment18_law hp hb hm hv
    (le_refl (0:ℝ))

end Selection
