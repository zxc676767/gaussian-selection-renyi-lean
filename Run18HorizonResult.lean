import Run18HorizonLarge

/-! Proposition 28. Its two parts have independent quantifiers.
The larger finite window and the companion supercritical result
are available separately. -/
noncomputable section
open Real Set Filter
open scoped Topology
namespace Selection


variable {ι : Type*} {F : Filter ι} {b f g : ι → ℝ} {z : ℝ} {n : ℕ}

theorem proposition28 [NeZero n] (hn : 3 ≤ n) :
    (∀ {a h : ℝ}, 1 < a → h ∈ Ioo 0 (log 2) →
      10 ≤ bandtest18K h → regime18E n (bandtest18K h) ≤ 1/10 →
      (a-1)*bandtest18U n a h ≤ 1/2 → Spread18Both n a h) ∧
    (∀ {ι : Type*} {F : Filter ι} {b f : ι → ℝ} {z : ℝ},
      z ∈ Ioo 0 horizon18Z → Tendsto b F (𝓝[>] 0) → (∀ᶠ i in F, 0 < f i) →
      Tendsto (fun i => b i*log (1/f i)) F (𝓝 z) →
      ∀ᶠ i in F, Spread18Both n (1+b i) (f i)) := by
  constructor
  · intro a h ha hh hK hE hu
    exact proposition28_finite hn ha hh hK hE hu
  intro ι F b f z hz hb hf ht
  exact proposition28_limit hn hz hb hf ht

end Selection
