import Run18TailMomentEquivalence
import Run18RecoverTailChart

/-! Apply the scalar equivalence to genuine entropy slices without
assuming any growth condition on the alphabet. -/
noncomputable section
open Real Set Filter
open scoped Topology
namespace Selection

variable {n : ℕ} {q : Fin n → ℝ} {u x h w r m v : ℝ}

variable {ι : Type*} {F : Filter ι} {b f X W : ι → ℝ}

variable {N : ι → ℕ} {Q : ∀ i, Fin (N i) → ℝ}

theorem tailmoment18_path (hp : 0 < m) (hb : Tendsto b F (𝓝[>] 0))
    (hm : Tendsto (fun i => centerlaw18M (b i) (f i)) F (𝓝 m))
    (hq : ∀ᶠ i in F, Law (Q i)) :
    ∀ᶠ i in F, TailMoment18 (b i) (f i) (recovertail18X (1+b i) (f i) (Q i))
      (tailmoment18K (b i) (Q i)) := by
  filter_upwards [hq,centerlaw18_domain hp hb hm,(tendsto_nhdsWithin_iff.mp hb).2]
    with i hi hd hu
  obtain ⟨hx,he⟩ := recovertail18_spec hi hd.1 hd.2.1
  exact tailmoment18_data hi hu hx he

theorem tailmoment18_chart (hp : 0 < m) (hb : Tendsto b F (𝓝[>] 0))
    (hm : Tendsto (fun i => centerlaw18M (b i) (f i)) F (𝓝 m))
    (hq : ∀ᶠ i in F, Law (Q i)) (hw : w ≤ 1) :
    Tendsto (fun i => tailmoment18K (b i) (Q i)) F (𝓝 w) ↔
      Tendsto (fun i => recovertail18X (1+b i) (f i) (Q i)/centerlaw18R (b i))
        F (𝓝 (tailmoment18Mass m w)) :=
  tailmoment18_iff hp hb hm (tailmoment18_path hp hb hm hq) hw

theorem tailmoment18_exact (hp : 0 < m) (hb : Tendsto b F (𝓝[>] 0))
    (hm : Tendsto (fun i => centerlaw18M (b i) (f i)) F (𝓝 m))
    (hq : ∀ᶠ i in F, Law (Q i)) :
    Tendsto (fun i => tailmoment18K (b i) (Q i)) F (𝓝 1) ↔
      Tendsto (fun i => recovertail18X (1+b i) (f i) (Q i)/centerlaw18R (b i)) F (𝓝 m) := by
  simpa only [tailmoment18_one] using tailmoment18_chart hp hb hm hq le_rfl

end Selection
