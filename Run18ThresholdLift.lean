import Run18WinningTransfer

/-! Lifting any family of optimizers to prices. No measurability of
the family as a function of the entropy order is needed. -/
noncomputable section
open Real Set Filter
open scoped Topology
namespace Selection


theorem threshold18_lift {n j : ℕ} [NeZero n] {p : ℝ → Fin n → ℝ} {h : ℝ}
    {a y z : ℝ → ℝ}
    (ho : ∀ᶠ s in 𝓝[>] (1:ℝ), Orbit11Opt true s h (p s) ∧
      Orbit11Levels (p s) j 1 (n-j-1) (a s) (y s) (z s)) :
    ∃ d x t : ℝ → ℝ, ∀ᶠ s in 𝓝[>] (1:ℝ),
      Winning18Data j (n-j-1) (s-1) (a s) (y s) (z s) (d s) (x s) (t s) := by
  have h0 (s : ℝ) : ∃ d x t : ℝ, 1 < s → Orbit11Opt true s h (p s) ∧
      Orbit11Levels (p s) j 1 (n-j-1) (a s) (y s) (z s) →
      Winning18Data j (n-j-1) (s-1) (a s) (y s) (z s) d x t := by
    by_cases hs : 1 < s ∧ Orbit11Opt true s h (p s) ∧
        Orbit11Levels (p s) j 1 (n-j-1) (a s) (y s) (z s)
    · obtain ⟨d,x,t,he⟩ := winning18_system hs.1 hs.2.1 hs.2.2
      exact ⟨d,x,t,fun _ _ => he⟩
    exact ⟨0,0,0,fun h1 h2 => False.elim (hs ⟨h1,h2⟩)⟩
  choose d x t H using h0
  refine ⟨d,x,t,?_⟩
  filter_upwards [self_mem_nhdsWithin,ho] with s hs hs'
  exact H s hs hs'

end Selection
