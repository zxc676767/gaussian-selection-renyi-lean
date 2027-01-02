import Run18TailSpectrumRange

/-! Closed-form endpoints for finite exponential and faster
alphabet growth. -/
noncomputable section
open Real Set Filter
open scoped Topology
namespace Selection

variable {n : ℕ} {u h w m v z : ℝ}

variable {ι : Type*} {F : Filter ι} {N : ι → ℕ} {b f : ι → ℝ}

theorem tailspectrum18_exponential [F.NeBot] (hp : 0 < m) (hb : Tendsto b F (𝓝[>] 0))
    (hm : Tendsto (fun i => centerlaw18M (b i) (f i)) F (𝓝 m))
    (hn : ∀ᶠ i in F, 0 < N i) (hz : Tendsto (fun i => b i*log (N i)) F (𝓝 z)) :
    {v | TailSpectrum18Hit F N b f v} = Icc (tailmoment18Mass m (exp (-z))) m := by
  have ht : Tendsto (fun i => tailspectrum18A (N i) (b i)) F (𝓝 (exp (-z))) :=
    (Real.continuous_exp.tendsto (-z)).comp hz.neg
  rw [tailspectrum18_range hp hb hm hn,tailspectrum18End,ht.limsup_eq]

theorem tailspectrum18_fast [F.NeBot] (hp : 0 < m) (hb : Tendsto b F (𝓝[>] 0))
    (hm : Tendsto (fun i => centerlaw18M (b i) (f i)) F (𝓝 m))
    (hn : ∀ᶠ i in F, 0 < N i) (hz : Tendsto (fun i => b i*log (N i)) F atTop) :
    {v | TailSpectrum18Hit F N b f v} = Icc (m*centerlaw18L) m := by
  have ht : Tendsto (fun i => tailspectrum18A (N i) (b i)) F (𝓝 0) :=
    Real.tendsto_exp_neg_atTop_nhds_zero.comp hz
  rw [tailspectrum18_range hp hb hm hn,tailspectrum18End,ht.limsup_eq,tailcriterion18_zero]

theorem tailspectrum18_single [F.NeBot] (hp : 0 < m) (hb : Tendsto b F (𝓝[>] 0))
    (hm : Tendsto (fun i => centerlaw18M (b i) (f i)) F (𝓝 m))
    (hn : ∀ᶠ i in F, 0 < N i) :
    {v | TailSpectrum18Hit F N b f v} = {m} ↔ tailspectrum18End F N b = 1 := by
  rw [tailspectrum18_range hp hb hm hn]
  have he := (tailspectrum18_bounds hb hn).1.2
  have ho := tailcriterion18_order hp
  constructor
  · intro h
    have hw := ho.monotoneOn (mem_Iic.mpr he) (mem_Iic.mpr le_rfl) he
    rw [tailmoment18_one] at hw
    have hl := left_mem_Icc.mpr hw
    rw [h,mem_singleton_iff] at hl
    exact ho.injOn (mem_Iic.mpr he) (mem_Iic.mpr le_rfl) (hl.trans (tailmoment18_one m).symm)
  intro h
  rw [h,tailmoment18_one,Icc_self]

end Selection
