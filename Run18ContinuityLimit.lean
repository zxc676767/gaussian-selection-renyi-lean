import Run18ContinuityOrder
import Run18ContinuityTriple
import Run18ContinuityRoot

/-! Every choice of optimizers has the same leading limits. In particular
the argument includes h = log (j+1), where the two limits coincide. -/
noncomputable section
open Real Set Filter
open scoped Topology
namespace Selection


variable {n j : ℕ} [NeZero n] {h u : ℝ}
  {p : ℝ → Fin n → ℝ} {x y z : ℝ → ℝ}

theorem continuity18_tail (hj : 0 < j) (hn : j+1 < n)
    (hh : h ∈ Ioc (log j) (log ((j:ℝ)+1)))
    (ho : ∀ᶠ a in 𝓝[>] (1:ℝ), Orbit11Opt true a h (p a) ∧
      Orbit11Levels (p a) j 1 (n-j-1) (x a) (y a) (z a)) :
    Tendsto z (𝓝[>] 1) (𝓝 0) := by
  refine tendsto_of_tendsto_of_tendsto_of_le_of_le' tendsto_const_nhds (continuity18_decay n)
    (ho.mono fun _ h => h.2.pos.le) ?_
  filter_upwards [ho,continuity18_band hj hn hh] with a ha ht
  obtain ⟨_,_,_,hl,hz,_⟩ := ht (p a) ha.1
  obtain ⟨i,hi⟩ := hl.exists_c
  exact (ha.2.lower i (hl.pos.trans_eq hi.symm)).trans (hi.trans_le hz.le)

theorem continuity18_limit (hj : 0 < j) (hn : j+1 < n)
    (hh : h ∈ Ioc (log j) (log ((j:ℝ)+1)))
    (hu : u ∈ Ioc 0 (continuity18R j)) (he : continuity18B j u = h)
    (ho : ∀ᶠ a in 𝓝[>] (1:ℝ), Orbit11Opt true a h (p a) ∧
      Orbit11Levels (p a) j 1 (n-j-1) (x a) (y a) (z a)) :
    Tendsto (fun a => (x a,y a,z a)) (𝓝[>] 1) (𝓝 (continuity18A j u,u,0)) := by
  have hc := continuity18_entropy (p := p) (h := h) (ho.mono fun _ ha => ⟨ha.1.1,ha.1.2.1⟩)
  have hm := hc.prod_mk_nhds (continuity18_tail hj hn hh ho)
  have hf := ho.mono fun _ ha => continuity18_table ha.1.1 ha.2
  refine continuity18_fiber (continuity18_compact j (n-j-1)) (continuity18_map _ _)
    (continuity18_unique hj _ (Ioc_subset_Icc_self hu)) (hf.mono fun _ h => h.1) ?_
  rw [he]
  exact hm.congr' (hf.mono fun _ h => h.2.symm)

end Selection
