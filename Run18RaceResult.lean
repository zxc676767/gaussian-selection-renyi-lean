import Run18RaceCluster

/-! Theorem 37, the minimum on the positive finite depth scale.
The limit is an attained infimum, including for an unbounded dimension scale. -/
noncomputable section
open Real Set Filter
open scoped Topology
namespace Selection

variable {ι : Type*} {l : Filter ι} {n : ι → ℕ} [∀ i, NeZero (n i)]
  {b h : ι → ℝ} {p : ∀ i, Fin (n i) → ℝ} {D U v T : ℝ} {S : Set ℝ}

theorem race18_finite [l.NeBot]
    (ho : ∀ᶠ i in l, 0 < h i ∧ Orbit11Opt false (1+b i) (h i) (p i))
    (hb : Tendsto b l (𝓝[>] 0))
    (hd : Tendsto (fun i => max (rare18T (b i) (h i)) 0) l (𝓝 D))
    (hp : 0 < D) (ht : Tendsto (fun i => floor18U (n i) (b i)) l (𝓝 T)) :
    ∃ x ∈ Icc (0:ℝ) T, IsLeast (race18G D '' Icc (0:ℝ) T) (race18G D x) ∧
      Tendsto (fun i => gaussianWidth (p i)/(h i*√(b i))) l (𝓝 (race18G D x)) := by
  have h' := race18_plan ho hb hd hp (race18_bound ht)
  obtain ⟨x,hx,he⟩ := h'.attained
  refine ⟨x,hx,he,?_⟩
  have hw := h'.value
  rw [he.csInf_eq] at hw
  exact hw

theorem race18_infinite [l.NeBot]
    (ho : ∀ᶠ i in l, 0 < h i ∧ Orbit11Opt false (1+b i) (h i) (p i))
    (hb : Tendsto b l (𝓝[>] 0))
    (hd : Tendsto (fun i => max (rare18T (b i) (h i)) 0) l (𝓝 D))
    (hp : 0 < D) (ht : Tendsto (fun i => floor18U (n i) (b i)) l atTop) :
    ∃ x ∈ Ici (0:ℝ), IsLeast (race18G D '' Ici (0:ℝ)) (race18G D x) ∧
      Tendsto (fun i => gaussianWidth (p i)/(h i*√(b i))) l (𝓝 (race18G D x)) := by
  have h' := race18_plan ho hb hd hp (race18_unbound ht)
  obtain ⟨x,hx,he⟩ := h'.attained
  refine ⟨x,hx,he,?_⟩
  have hw := h'.value
  rw [he.csInf_eq] at hw
  exact hw

end Selection
