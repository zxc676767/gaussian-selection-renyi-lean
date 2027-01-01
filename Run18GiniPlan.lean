import Run18GiniBox
import Run18GiniPositive

/-! The ambient scale need only converge after clipping at the scalar minimizer. -/
noncomputable section
open Real Set Filter
open scoped Topology
namespace Selection

structure Gini18Plan {ι : Type*} (l : Filter ι) {n : ι → ℕ} [∀ i, NeZero (n i)]
    (b h : ι → ℝ) (p : ∀ i, Fin (n i) → ℝ) (v : ℝ) : Prop where
  pos : 0 < v
  order : Tendsto b l (𝓝[>] 0)
  depth : Tendsto (fun i => max (rare18T (b i) (h i)) 0) l (𝓝 0)
  scale : Tendsto (fun i => floor18T (b i) (h i)) l (𝓝 0)
  opt : ∀ᶠ i in l, Gini18Level (b i) (h i) ∧ Orbit11Opt false (1+b i) (h i) (p i)
  cap : Tendsto (fun i => min floor18Z (floor18U (n i) (b i))) l (𝓝 v)

variable {ι : Type*} {l : Filter ι} {n : ι → ℕ} [∀ i, NeZero (n i)]
  {b h : ι → ℝ} {p : ∀ i, Fin (n i) → ℝ} {U v : ℝ}

theorem Gini18Plan.refineFilter (s : Gini18Plan l b h p v)
    {f : Filter ι} (hf : f ≤ l) : Gini18Plan f b h p v :=
  ⟨s.pos,s.order.mono_left hf,s.depth.mono_left hf,s.scale.mono_left hf,
    s.opt.filter_mono hf,s.cap.mono_left hf⟩

theorem Gini18Plan.box (s : Gini18Plan l b h p v) :
    ∀ᶠ i in l, floor18S (p i) (b i) ∈ Icc (0:ℝ) 4 ∧
      floor18S (p i) (b i) ≤ floor18U (n i) (b i) := by
  filter_upwards [s.opt,s.order.eventually (Ioc_mem_nhdsGT (by norm_num : (0:ℝ)<1/5))]
    with i hi hh using gini18_box hi.1 hi.2 hh.2

theorem Gini18Plan.trial [l.NeBot] (s : Gini18Plan l b h p v) :
    v ≤ floor18Z ∧ ∃ z : ι → ℝ, Tendsto z l (𝓝 (floor18F v)) ∧
      ∀ᶠ i in l, race18Z (b i) (h i) (gaussianWidth (p i)) ≤ z i := by
  have hz := le_of_tendsto s.cap (Eventually.of_forall fun _ => min_le_left _ _)
  have hh := (tendsto_const_nhds (x := v)).min s.cap
  rw [min_self] at hh
  simp only [←min_assoc,min_eq_left hz] at hh
  obtain ⟨u,z,he,hu⟩ := gini18_approx s.opt s.order s.pos s.scale hh
  exact ⟨hz,z,gini18_data s.order s.depth he s.pos (hu.mono fun _ hi => hi.2),
    hu.mono fun _ hi => hi.1⟩

end Selection
