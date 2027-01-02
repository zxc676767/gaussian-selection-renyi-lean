import Run18TailSpectrumInterval

/-! The lower endpoints may oscillate. Truncation avoids assuming
that beta times the logarithm of the alphabet has a limit. -/
noncomputable section
open Real Set Filter
open scoped Topology
namespace Selection

variable {n : ℕ} {u h w m v z : ℝ}

variable {ι : Type*} {F : Filter ι} {N : ι → ℕ} {b f : ι → ℝ}

def TailSpectrum18Fit (F : Filter ι) (N : ι → ℕ) (b : ι → ℝ) (w : ℝ) : Prop :=
  w ∈ Icc (0:ℝ) 1 ∧ Tendsto (fun i => max w (tailspectrum18A (N i) (b i))) F (𝓝 w)

def tailspectrum18Q (n : ℕ) (u w : ℝ) : Fin n → ℝ := by
  classical
  exact if H : 0 < n ∧ 0 < u ∧ w ∈ Icc (tailspectrum18A n u) 1 then
    Classical.choose (tailspectrum18_realize H.1 H.2.1 H.2.2) else 0

theorem tailspectrum18_spec (hn : 0 < n) (hu : 0 < u)
    (hw : w ∈ Icc (tailspectrum18A n u) 1) :
    Law (tailspectrum18Q n u w) ∧ tailmoment18K u (tailspectrum18Q n u w) = w := by
  rw [tailspectrum18Q,dif_pos (show 0 < n ∧ 0 < u ∧ w ∈ Icc (tailspectrum18A n u) 1 from
    ⟨hn,hu,hw⟩)]
  exact Classical.choose_spec (tailspectrum18_realize hn hu hw)

theorem tailspectrum18_choose (hb : Tendsto b F (𝓝[>] 0)) (hn : ∀ᶠ i in F, 0 < N i)
    (hw : TailSpectrum18Fit F N b w) :
    ∃ Q : ∀ i, Fin (N i) → ℝ, (∀ᶠ i in F, Law (Q i)) ∧
      Tendsto (fun i => tailmoment18K (b i) (Q i)) F (𝓝 w) := by
  let Z := fun i => max w (tailspectrum18A (N i) (b i))
  let Q := fun i => tailspectrum18Q (N i) (b i) (Z i)
  have hh : ∀ᶠ i in F, Law (Q i) ∧ tailmoment18K (b i) (Q i) = Z i := by
    filter_upwards [hn,(tendsto_nhdsWithin_iff.mp hb).2] with i hi hu
    exact tailspectrum18_spec hi hu ⟨le_max_right _ _,
      max_le hw.1.2 (tailspectrum18_min hi hu).2⟩
  exact ⟨Q,hh.mono fun _ hi => hi.1,hw.2.congr' (hh.mono fun _ hi => hi.2.symm)⟩

end Selection
