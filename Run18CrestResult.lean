import Run18CrestMinimum
import Run18CrestShape
import Run18RaceResult

/-! Joint support and value limits at all finite positive depths. -/
noncomputable section
open Real Set Filter
open scoped Topology
namespace Selection

variable {ι : Type*} {l : Filter ι} {n : ι → ℕ} [∀ i, NeZero (n i)]
  {b h : ι → ℝ} {p : ∀ i, Fin (n i) → ℝ} {D U v T : ℝ} {S : Set ℝ}

theorem crest18_finite [l.NeBot]
    (ho : ∀ᶠ i in l, 0 < h i ∧ Orbit11Opt false (1+b i) (h i) (p i))
    (hb : Tendsto b l (𝓝[>] 0))
    (hd : Tendsto (fun i => max (rare18T (b i) (h i)) 0) l (𝓝 D))
    (hp : 0 < D) (ht : Tendsto (fun i => floor18U (n i) (b i)) l (𝓝 T)) :
    Tendsto (fun i => 2*b i*log (positiveSupport (p i)).card) l (𝓝 (min T (crest18U D))) ∧
    Tendsto (fun i => gaussianWidth (p i)/(h i*√(b i))) l
      (𝓝 (race18G D (min T (crest18U D)))) := by
  have hs := race18_plan ho hb hd hp (race18_bound ht)
  have h : ∀ x ∈ Icc (0:ℝ) T, IsLeast (race18G D '' Icc (0:ℝ) T) (race18G D x) →
      x = min T (crest18U D) := by
    intro x hx he
    by_contra hn
    obtain ⟨ha,hv,hk⟩ := crest18_min hp (hx.1.trans hx.2)
    exact (hk x hx hn).not_le (he.2 ⟨_,⟨ha,hv⟩,rfl⟩)
  obtain ⟨x,hx,hk,hw⟩ := race18_finite ho hb hd hp ht
  rw [h x hx hk] at hw
  exact ⟨hs.support h,hw⟩

theorem crest18_infinite [l.NeBot]
    (ho : ∀ᶠ i in l, 0 < h i ∧ Orbit11Opt false (1+b i) (h i) (p i))
    (hb : Tendsto b l (𝓝[>] 0))
    (hd : Tendsto (fun i => max (rare18T (b i) (h i)) 0) l (𝓝 D))
    (hp : 0 < D) (ht : Tendsto (fun i => floor18U (n i) (b i)) l atTop) :
    Tendsto (fun i => 2*b i*log (positiveSupport (p i)).card) l (𝓝 (crest18U D)) ∧
    Tendsto (fun i => gaussianWidth (p i)/(h i*√(b i))) l
      (𝓝 (race18G D (crest18U D))) := by
  have hs := race18_plan ho hb hd hp (race18_unbound ht)
  have h : ∀ x ∈ Ici (0:ℝ), IsLeast (race18G D '' Ici (0:ℝ)) (race18G D x) →
      x = crest18U D := by
    intro x hx he
    by_contra hn
    exact (crest18_best hp hx hn).not_le (he.2 ⟨_,crest18_nonneg hp.le,rfl⟩)
  obtain ⟨x,hx,hk,hw⟩ := race18_infinite ho hb hd hp ht
  rw [h x hx hk] at hw
  exact ⟨hs.support h,hw⟩

end Selection
