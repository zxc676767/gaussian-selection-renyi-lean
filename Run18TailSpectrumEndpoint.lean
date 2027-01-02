import Run18TailSpectrumFit

/-! Resolve the truncation condition by a single limsup. -/
noncomputable section
open Real Set Filter
open scoped Topology
namespace Selection

variable {n : ℕ} {u h w m v z : ℝ}

variable {ι : Type*} {F : Filter ι} {N : ι → ℕ} {b f : ι → ℝ}

def tailspectrum18End (F : Filter ι) (N : ι → ℕ) (b : ι → ℝ) :=
  limsup (fun i => tailspectrum18A (N i) (b i)) F

theorem tailspectrum18_bounds [F.NeBot] (hb : Tendsto b F (𝓝[>] 0))
    (hn : ∀ᶠ i in F, 0 < N i) :
    tailspectrum18End F N b ∈ Icc (0:ℝ) 1 ∧
    (∀ t : ℝ, tailspectrum18End F N b ≤ t ↔
      ∀ a > t, ∀ᶠ i in F, tailspectrum18A (N i) (b i) < a) := by
  let A := fun i => tailspectrum18A (N i) (b i)
  have h1 : ∀ᶠ i in F, A i ≤ 1 := by
    filter_upwards [hn,(tendsto_nhdsWithin_iff.mp hb).2] with i hi hu
    exact (tailspectrum18_min hi hu).2
  have h2 : ∀ᶠ i in F, 0 ≤ A i := Eventually.of_forall fun _ => (exp_pos _).le
  have hu : F.IsBoundedUnder (· ≤ ·) A := ⟨1,h1⟩
  have hd : F.IsBoundedUnder (· ≥ ·) A := ⟨0,h2⟩
  have hc := hd.isCoboundedUnder_le
  refine ⟨⟨?_,limsup_le_of_le hc h1⟩,fun _ => limsup_le_iff hc hu⟩
  apply le_limsup_of_le hu
  intro a ha
  obtain ⟨i,hi,hj⟩ := (h2.and ha).exists
  exact hi.trans hj

theorem tailspectrum18_resolve [F.NeBot] (hb : Tendsto b F (𝓝[>] 0))
    (hn : ∀ᶠ i in F, 0 < N i) :
    TailSpectrum18Fit F N b w ↔ w ∈ Icc (tailspectrum18End F N b) 1 := by
  obtain ⟨hl,hh⟩ := tailspectrum18_bounds hb hn
  constructor
  · rintro ⟨hw,ht⟩
    refine ⟨(hh w).mpr ?_,hw.2⟩
    intro a ha
    filter_upwards [ht.eventually (gt_mem_nhds ha)] with i hi
    exact (max_lt_iff.mp hi).2
  intro hw
  refine ⟨⟨hl.1.trans hw.1,hw.2⟩,tendsto_order.mpr ⟨?_,?_⟩⟩
  · intro a ha
    exact Eventually.of_forall fun _ => ha.trans_le (le_max_left _ _)
  intro a ha
  filter_upwards [(hh w).mp hw.1 a ha] with i hi using max_lt ha hi

end Selection
