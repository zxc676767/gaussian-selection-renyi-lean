import Run18TailSpectrumEndpoint
import Run18TailSpectrumResult
import Run18TailCriterionOrder

/-! All limiting rescaled tail masses form a closed interval.
Even for oscillating growth the left endpoint is attained. -/
noncomputable section
open Real Set Filter
open scoped Topology
namespace Selection

variable {n : ℕ} {u h w m v z : ℝ}

variable {ι : Type*} {F : Filter ι} {N : ι → ℕ} {b f : ι → ℝ}

theorem tailspectrum18_continuous (m : ℝ) :
    ContinuousOn (tailmoment18Mass m) (Iic 1) := by
  have hc : Continuous tailmoment18D :=
    continuous_const.sub (continuous_id.mul continuous_const)
  exact continuousOn_const.div hc.continuousOn
    (fun _ hw => (tailmoment18_positive (mem_Iic.mp hw)).ne')

theorem tailspectrum18_image (hp : 0 < m) (hz : z ≤ 1) :
    (∃ w ∈ Icc z 1, v = tailmoment18Mass m w) ↔
      v ∈ Icc (tailmoment18Mass m z) m := by
  have ho := (tailcriterion18_order hp).monotoneOn
  constructor
  · rintro ⟨w,hw,rfl⟩
    have h1 := mem_Iic.mpr hw.2
    have hl := ho (mem_Iic.mpr hz) h1 hw.1
    have hh := ho h1 (mem_Iic.mpr le_rfl) hw.2
    rw [tailmoment18_one] at hh
    exact ⟨hl,hh⟩
  intro hv
  have hc : ContinuousOn (tailmoment18Mass m) (Icc z 1) :=
    (tailspectrum18_continuous m).mono Icc_subset_Iic_self
  have ht := intermediate_value_Icc hz hc
  rw [tailmoment18_one] at ht
  obtain ⟨w,hw,he⟩ := ht hv
  exact ⟨w,hw,he.symm⟩

theorem tailspectrum18_range [F.NeBot] (hp : 0 < m) (hb : Tendsto b F (𝓝[>] 0))
    (hm : Tendsto (fun i => centerlaw18M (b i) (f i)) F (𝓝 m))
    (hn : ∀ᶠ i in F, 0 < N i) :
    {v | TailSpectrum18Hit F N b f v} =
      Icc (tailmoment18Mass m (tailspectrum18End F N b)) m := by
  ext v
  simp only [mem_setOf_eq,tailspectrum18_iff hp hb hm hn,tailspectrum18_resolve hb hn]
  exact tailspectrum18_image hp (tailspectrum18_bounds hb hn).1.2

end Selection
