import Run18LawCompact

noncomputable section
open Real Set Filter
open scoped Topology
namespace Selection

variable {ι : Type*} {l : Filter ι} {n : ι → ℕ} [∀ i, NeZero (n i)]
  {b h : ι → ℝ} {p : ∀ i, Fin (n i) → ℝ} {t D T : ℝ}

structure Law18Plan {ι : Type*} (l : Filter ι) {n : ι → ℕ} [∀ i, NeZero (n i)]
    (b h : ι → ℝ) (p : ∀ i, Fin (n i) → ℝ) (D t : ℝ) : Prop where
  opt : ∀ᶠ i in l, 0 < h i ∧ Orbit11Opt false (1+b i) (h i) (p i)
  order : Tendsto b l (𝓝[>] 0)
  depth : Tendsto (fun i => max (rare18T (b i) (h i)) 0) l (𝓝 D)
  scale : Tendsto (fun i => floor18T (b i) (h i)) l (𝓝 t)
  dpos : 0 ≤ D
  tpos : 0 ≤ t

theorem Law18Plan.bopt (s : Law18Plan l b h p D t) :
    ∀ᶠ i in l, 0 < b i ∧ Orbit11Opt false (1+b i) (h i) (p i) := by
  filter_upwards [s.opt,s.order.eventually self_mem_nhdsWithin] with i hi he using ⟨he,hi.2⟩

theorem Law18Plan.target (s : Law18Plan l b h p D t) :
    Tendsto (fun i => max (floor18T (b i) (h i)) (crest18U (max (rare18T (b i) (h i)) 0)))
      l (𝓝 (max t (crest18U D))) := s.scale.max (law18_crest s.dpos s.depth)

theorem Law18Plan.split [l.NeBot] (s : Law18Plan l b h p D t) (hp : 0 < D) :
    t = 0 := by
  have ht := (race18_level s.order (s.opt.mono fun _ hi => hi.1) s.depth hp).2
  have hb : Tendsto b l (𝓝 0) := rare18_zero.comp s.order
  apply tendsto_nhds_unique s.scale
  apply tendsto_of_tendsto_of_tendsto_of_le_of_le' tendsto_const_nhds (floor18_mesh_limit hb)
  · filter_upwards [ht] with i hi using
      mul_nonneg (by linarith only [hi.order.1] : 0 ≤ 2*b i) hi.level.1.le
  filter_upwards [ht] with i hi using
    mul_le_mul_of_nonneg_left hi.level.2.le (by linarith only [hi.order.1] : 0 ≤ 2*b i)

end Selection
