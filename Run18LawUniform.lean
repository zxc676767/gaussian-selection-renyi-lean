import Run18LawLimit

/-! Uniformity over all dimensions and all positive feasible entropy levels.
The input type is independent of the order parameter. -/
noncomputable section
open Real Set Filter
open scoped Filter
open scoped Topology
namespace Selection

structure Law18Input where
  n : ℕ
  nz : NeZero n
  h : ℝ
  p : Fin n → ℝ

theorem law18_uniform {ε : ℝ} (he : 0 < ε) :
    ∀ᶠ b : ℝ in 𝓝[>] 0, ∀ (n : ℕ) [NeZero n] (h : ℝ) (p : Fin n → ℝ),
      0 < h → Orbit11Opt false (1+b) h p →
      |2*b*log (positiveSupport p).card -
        min (2*b*log n) (max (2*b*h) (crest18U (max (-2*b*log h) 0)))| < ε := by
  letI : Nonempty Law18Input := ⟨⟨1,inferInstance,0,fun _ => 1⟩⟩
  let bad (b : ℝ) (a : Law18Input) :=
    letI : NeZero a.n := a.nz
    0 < a.h ∧ Orbit11Opt false (1+b) a.h a.p ∧ ε ≤ law18Error a.p b a.h
  let a (b : ℝ) := Classical.epsilon (bad b)
  let f := (𝓝[>] (0:ℝ)) ⊓ 𝓟 {b | ∃ q, bad b q}
  have hh : ∀ᶠ b in f, bad b (a b) := by
    have h₀ : ∀ᶠ b in f, ∃ q, bad b q :=
      (show ∀ᶠ b in 𝓟 {b | ∃ q, bad b q}, ∃ q, bad b q from
        eventually_principal.mpr fun _ hb => hb).filter_mono inf_le_right
    exact h₀.mono fun _ h => Classical.epsilon_spec h
  letI : ∀ b : ℝ, NeZero (a b).n := fun b => (a b).nz
  have ht := law18_limit (n := fun b => (a b).n) (p := fun b => (a b).p)
    (h := fun b => (a b).h) (b := fun b => b)
    (show Tendsto (fun b : ℝ => b) f (𝓝[>] 0) from tendsto_id.mono_left inf_le_left)
    (hh.mono fun _ h => ⟨h.1,h.2.1⟩)
  have hs : ∀ᶠ b in f, False := (hh.and ((tendsto_order.mp ht).2 ε he)).mono
    fun _ h => h.2.not_le h.1.2.2
  have hm := eventually_inf_principal.mp hs
  filter_upwards [hm] with b hb
  intro n hn h p hp ho
  by_contra! hbad
  exact hb ⟨⟨n,hn,h,p⟩,hp,ho,hbad⟩

end Selection
