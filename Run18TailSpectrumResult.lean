import Run18TailSpectrumPositive
import Run18TailSpectrumFit

/-! Exact spectrum of tail mass limits for arbitrary growth of the alphabet. -/
noncomputable section
open Real Set Filter
open scoped Topology
namespace Selection

variable {n : ℕ} {u h w m v z : ℝ}

variable {ι : Type*} {F : Filter ι} {N : ι → ℕ} {b f : ι → ℝ}

def TailSpectrum18Hit (F : Filter ι) (N : ι → ℕ) (b f : ι → ℝ) (v : ℝ) : Prop :=
  ∃ P : ∀ i, Fin (N i+1) → ℝ,
    (∀ᶠ i in F, Law (P i) ∧ entropy (1+b i) (P i) = f i ∧ ∀ k, P i k ≤ P i 0) ∧
    Tendsto (fun i => (1-P i 0)/centerlaw18R (b i)) F (𝓝 v)

theorem tailspectrum18_sufficient (hp : 0 < m) (hb : Tendsto b F (𝓝[>] 0))
    (hm : Tendsto (fun i => centerlaw18M (b i) (f i)) F (𝓝 m))
    (hn : ∀ᶠ i in F, 0 < N i) (hw : TailSpectrum18Fit F N b w) :
    TailSpectrum18Hit F N b f (tailmoment18Mass m w) := by
  obtain ⟨Q,hq,ht⟩ := tailspectrum18_choose hb hn hw
  refine ⟨fun i => recovertail18Chart (1+b i) (f i) (Q i),?_,?_⟩
  · filter_upwards [hq,centerlaw18_domain hp hb hm] with i hi hd
    exact recovertail18_valid hi hd.1 hd.2.1
  have hu := (tailmoment18_chart hp hb hm hq hw.1.2).mp ht
  simpa only [recovertail18Chart,recovertail18_zero,sub_sub_cancel] using hu

theorem tailspectrum18_iff [F.NeBot] (hp : 0 < m) (hb : Tendsto b F (𝓝[>] 0))
    (hm : Tendsto (fun i => centerlaw18M (b i) (f i)) F (𝓝 m))
    (hn : ∀ᶠ i in F, 0 < N i) :
    TailSpectrum18Hit F N b f v ↔ ∃ w, TailSpectrum18Fit F N b w ∧ v = tailmoment18Mass m w := by
  constructor
  · rintro ⟨P,hv,ht⟩
    let Q := fun i => recovertail18Q (P i)
    have hs := tailmoment18_marked hp hb hm hv
    have hq : ∀ᶠ i in F, Law (Q i) := hs.mono fun _ h => h.1
    have hh : ∀ᶠ i in F, TailMoment18 (b i) (f i) (1-P i 0) (tailmoment18K (b i) (Q i)) :=
      hs.mono fun _ h => h.2
    have hv' := tailspectrum18_positive hp hb hm hh ht
    have hc := tailmoment18_recover hv' hb hm hh ht
    have hw := tailspectrum18_fit hb hq hc
    exact ⟨_,hw,tendsto_nhds_unique ht (tailmoment18_limit hp hb hm hh hw.1.2 hc)⟩
  rintro ⟨w,hw,rfl⟩
  exact tailspectrum18_sufficient hp hb hm hn hw

end Selection
