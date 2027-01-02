import Run18TraceShannon

/-! A compact inverse principle at a single fiber. -/
noncomputable section
open Real Set Filter
open scoped Topology
namespace Selection


theorem continuity18_fiber {X Y ι : Type*} [TopologicalSpace X] [TopologicalSpace Y]
    [T2Space Y] {l : Filter ι} {K : Set X} {f : X → Y} {y : Y} {x : X} {u : ι → X}
    (hc : IsCompact K) (hf : Continuous f)
    (hu : ∀ z ∈ K, f z = y → z = x) (hk : ∀ᶠ i in l, u i ∈ K)
    (ht : Tendsto (fun i => f (u i)) l (𝓝 y)) : Tendsto u l (𝓝 x) := by
  apply tendsto_def.mpr
  intro s hs
  obtain ⟨v,hvs,hv,hx⟩ := mem_nhds_iff.mp hs
  have he : y ∈ (f '' (K ∩ vᶜ))ᶜ := by
    rintro ⟨z,⟨hz,hz'⟩,he⟩
    exact hz' ((hu z hz he).symm ▸ hx)
  have ho := ((hc.inter_right hv.isClosed_compl).image hf).isClosed.isOpen_compl
  filter_upwards [hk,ht.eventually (ho.eventually_mem he)] with i hi hi'
  apply hvs
  by_contra hn
  exact hi' ⟨u i,⟨hi,hn⟩,rfl⟩

abbrev Continuity18Triple := ℝ × ℝ × ℝ

def continuity18K (j m : ℕ) :=
  {q : Continuity18Triple | q ∈ Icc (0,0,0) (1,1,1) ∧ q.2.1 ≤ q.1 ∧
    j*q.1+q.2.1+m*q.2.2 = 1}

def continuity18Map (j m : ℕ) (q : Continuity18Triple) :=
  (j*negMulLog q.1 + negMulLog q.2.1 + m*negMulLog q.2.2,q.2.2)

theorem continuity18_compact (j m : ℕ) : IsCompact (continuity18K j m) :=
  isCompact_Icc.inter_right ((isClosed_le (by fun_prop : Continuous
    (fun q : Continuity18Triple => q.2.1)) continuous_fst).inter
      (isClosed_eq (by fun_prop) continuous_const))

theorem continuity18_map (j m : ℕ) : Continuous (continuity18Map j m) := by
  unfold continuity18Map
  exact (((continuous_const.mul (continuous_negMulLog.comp continuous_fst)).add
    (continuous_negMulLog.comp (continuous_fst.comp continuous_snd))).add
    (continuous_const.mul (continuous_negMulLog.comp (continuous_snd.comp continuous_snd)))).prod_mk
      (continuous_snd.comp continuous_snd)

end Selection
