import Run18RaceMove
import Run18RaceLevel

noncomputable section
open Real Set Filter
open scoped Topology
namespace Selection

structure Race18Plan {ι : Type*} (l : Filter ι) {n : ι → ℕ} [∀ i, NeZero (n i)]
    (b h : ι → ℝ) (p : ∀ i, Fin (n i) → ℝ) (D : ℝ) (S : Set ℝ) : Prop where
  pos : 0 < D
  order : Tendsto b l (𝓝[>] 0)
  depth : Tendsto (fun i => rare18T (b i) (h i)) l (𝓝 D)
  opt : ∀ᶠ i in l, Rare18Level (b i) (h i) ∧ Orbit11Opt false (1+b i) (h i) (p i)
  cap : Race18Cap l (fun i => floor18U (n i) (b i)) S

variable {ι : Type*} {l : Filter ι} {n : ι → ℕ} [∀ i, NeZero (n i)]
  {b h : ι → ℝ} {p : ∀ i, Fin (n i) → ℝ} {D U v T : ℝ} {S : Set ℝ}

theorem race18_plan (ho : ∀ᶠ i in l, 0 < h i ∧ Orbit11Opt false (1+b i) (h i) (p i))
    (hb : Tendsto b l (𝓝[>] 0))
    (hd : Tendsto (fun i => max (rare18T (b i) (h i)) 0) l (𝓝 D))
    (hp : 0 < D) (hc : Race18Cap l (fun i => floor18U (n i) (b i)) S) :
    Race18Plan l b h p D S := by
  obtain ⟨ht,he⟩ := race18_level hb (ho.mono fun _ hi => hi.1) hd hp
  exact ⟨hp,hb,ht,he.and (ho.mono fun _ hi => hi.2),hc⟩

theorem Race18Plan.box (s : Race18Plan l b h p D S) :
    ∀ᶠ i in l, floor18S (p i) (b i) ∈ Icc (0:ℝ) 4 ∧
      floor18S (p i) (b i) ≤ floor18U (n i) (b i) := by
  have hw := dagger18_window floor18_z_pos
    (dagger18_point.bounds.2.1.trans (by norm_num : (3:ℝ)<4))
  filter_upwards [s.opt,s.order.eventually hw] with i hi hh using race18_inside hi.1 hi.2 hh.2

theorem Race18Plan.refineFilter (s : Race18Plan l b h p D S)
    {f : Filter ι} (hf : f ≤ l) : Race18Plan f b h p D S := by
  refine ⟨s.pos,s.order.mono_left hf,s.depth.mono_left hf,s.opt.filter_mono hf,?_,?_⟩
  · intro v hv
    exact ⟨(s.cap.trial v hv).1,(s.cap.trial v hv).2.mono_left hf⟩
  intro g hg
  exact s.cap.closed g (hg.trans hf)

end Selection
