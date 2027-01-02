import Run18TailMomentChart

/-! Conditional entropy gives the exact obstruction to preserving
the mass m on unrestricted alphabets. -/
noncomputable section
open Real Set Filter
open scoped Topology
namespace Selection

variable {n : ℕ} {q : Fin n → ℝ} {u x h w r m v : ℝ}

variable {ι : Type*} {F : Filter ι} {b f X W : ι → ℝ}

variable {N : ι → ℕ} {Q : ∀ i, Fin (N i) → ℝ}

theorem tailmoment18_entropy (hq : Law q) (hu : 0 < u) :
    tailmoment18K u q = exp (-(u*entropy (1+u) q)) := tailmass18_power hq hu rfl

theorem tailmoment18_log (hb : Tendsto b F (𝓝[>] 0)) (hq : ∀ᶠ i in F, Law (Q i))
    (z : ℝ) :
    Tendsto (fun i => b i*entropy (1+b i) (Q i)) F (𝓝 z) ↔
      Tendsto (fun i => tailmoment18K (b i) (Q i)) F (𝓝 (exp (-z))) := by
  constructor
  · intro ht
    apply ((Real.continuous_exp.tendsto (-z)).comp ht.neg).congr'
    filter_upwards [hq,(tendsto_nhdsWithin_iff.mp hb).2] with i hi hu
    exact (tailmoment18_entropy hi hu).symm
  intro ht
  have hl := (ht.log (exp_pos _).ne').neg
  rw [log_exp,neg_neg] at hl
  apply hl.congr'
  filter_upwards [hq,(tendsto_nhdsWithin_iff.mp hb).2] with i hi hu
  rw [tailmoment18_entropy hi hu,log_exp,neg_neg]

theorem tailmoment18_critical (hp : 0 < m) (hb : Tendsto b F (𝓝[>] 0))
    (hm : Tendsto (fun i => centerlaw18M (b i) (f i)) F (𝓝 m))
    (hq : ∀ᶠ i in F, Law (Q i)) :
    Tendsto (fun i => b i*entropy (1+b i) (Q i)) F (𝓝 0) ↔
      Tendsto (fun i => recovertail18X (1+b i) (f i) (Q i)/centerlaw18R (b i)) F (𝓝 m) := by
  rw [tailmoment18_log hb hq,neg_zero,exp_zero,tailmoment18_exact hp hb hm hq]

end Selection
