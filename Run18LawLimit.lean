import Run18LawError

/-! No regularity of the dimension, the entropy, or the choice of a minimizer
is required. In particular the two scaled parameters may oscillate. -/
noncomputable section
open Real Set Filter
open scoped Topology
namespace Selection

variable {ι : Type*} {l : Filter ι} {n : ι → ℕ} [∀ i, NeZero (n i)]
  {b h : ι → ℝ} {p : ∀ i, Fin (n i) → ℝ} {t D T : ℝ}

theorem law18_limit (hb : Tendsto b l (𝓝[>] 0))
    (ho : ∀ᶠ i in l, 0 < h i ∧ Orbit11Opt false (1+b i) (h i) (p i)) :
    Tendsto (fun i => law18Error (p i) (b i) (h i)) l (𝓝 0) := by
  apply (Filter.tendsto_iff_ultrafilter _ _ _).mpr
  intro f hf
  have hb' := hb.mono_left hf
  have ho' := ho.filter_mono hf
  have hh : ∀ᶠ i in f, (4 ≤ max (rare18T (b i) (h i)) 0 ∨ 4 ≤ floor18T (b i) (h i)) ∨
      (max (rare18T (b i) (h i)) 0 ≤ 4 ∧ floor18T (b i) (h i) ≤ 4) := by
    apply Eventually.of_forall
    intro i
    by_cases h₁ : 4 ≤ max (rare18T (b i) (h i)) 0
    · exact Or.inl (Or.inl h₁)
    by_cases h₂ : 4 ≤ floor18T (b i) (h i)
    · exact Or.inl (Or.inr h₂)
    exact Or.inr ⟨le_of_not_ge h₁,le_of_not_ge h₂⟩
  rcases Ultrafilter.eventually_or.mp hh with he|he
  · exact law18_far hb' ho' he
  have h₁ : ∀ᶠ i in f, max (rare18T (b i) (h i)) 0 ∈ Icc (0:ℝ) 4 :=
    he.mono fun i hi => ⟨le_max_right _ _,hi.1⟩
  have h₂ : ∀ᶠ i in f, floor18T (b i) (h i) ∈ Icc (0:ℝ) 4 := by
    filter_upwards [hb'.eventually self_mem_nhdsWithin,ho',he] with i hx hy hz
    have hp : 0 < b i := hx
    exact ⟨mul_nonneg (by positivity : 0 ≤ 2*b i) hy.1.le,hz.2⟩
  obtain ⟨D,hD,hd⟩ := law18_bounded h₁
  obtain ⟨t,ht,hs⟩ := law18_bounded h₂
  exact (show Law18Plan f b h p D t from ⟨ho',hb',hd,hs,hD,ht⟩).error

end Selection
