import Run18OrdersPhase

/-! A single proposition for Theorem 17 apart from the final selection
statement. Endpoints are spelled out independently of the shape notation. -/
noncomputable section
open MeasureTheory ProbabilityTheory Real Set Filter
open scoped Topology
namespace Selection


structure Orders18Independent : Prop where
  support (n : ℕ) [NeZero n] {a h : ℝ} {p : Fin n → ℝ} :
    1 < a → 0 < h → Orbit11Opt true a h p → ∀ i, 0 < p i
  endpoints (n : ℕ) [NeZero n] {a : ℝ} (upper : Bool) :
    1 < a → {p : Fin n → ℝ | Orbit11Opt upper a 0 p} = range (run18Atom n) ∧
      {p : Fin n → ℝ | Orbit11Opt upper a (log n) p} = {run18Flat n}
  highMin (n : ℕ) [NeZero n] {a h : ℝ} :
    triadOrder ≤ a → h ∈ Icc 0 (log n) →
    ∃ P : Fin n → ℝ, Law P ∧ entropy a P = h ∧ Antitone P ∧
      (positiveSupport P).card = ⌈exp h⌉₊ ∧
      (TwoPattern P ⌈exp h⌉₊ 0 ∨ TwoPattern P (⌈exp h⌉₊-1) 1) ∧
      {q : Fin n → ℝ | Orbit11Opt false a h q} =
        range (fun σ : Equiv.Perm (Fin n) => P ∘ σ)
  highMax (n : ℕ) [NeZero n] {a h : ℝ} :
    triadOrder ≤ a → h ∈ Ioo 0 (log n) →
    ∃ Q : Fin n → ℝ, TwoPattern Q 1 (n-1) ∧
      {q : Fin n → ℝ | Orbit11Opt true a h q} =
        range (fun σ : Equiv.Perm (Fin n) => Q ∘ σ)
  reversal {a : ℝ} :
    1 < a → a < triadOrder → bound11Floor a ∈ Ioo 0 (log 3) ∧
    ∀ h ∈ Ico (bound11Floor a) (log 3), ∃ p q : Fin 3 → ℝ,
      Orbit11Opt true a h p ∧ smallEnd p ∧ ¬rankUpper p ∧
      Orbit11Opt false a h q ∧ rankUpper q ∧ ¬smallEnd q ∧
      gaussianWidth q < gaussianWidth p
  phase (n : ℕ) [NeZero n] :
    2 < n → 1 < ray18Tau n ∧ ray18Tau n ≤ triadOrder ∧
      (∀ a : ℝ, 1 < a → (Orders18All n a ↔ ray18Tau n ≤ a)) ∧
      ∀ a : ℝ, ray18Tau n < a → Orders18Exact n a
  critical : Tendsto (fun j : ℕ => barrier18K (j+3)*(ray18Tau (j+3)-1))
    atTop (𝓝 (1/(√π * log 2)))
  large {a : ℝ} : 1 < a → ∀ᶠ j : ℕ in atTop, Orders18Exact (j+3) a
  value {a h : ℝ} : 1 < a → 0 < h →
    Tendsto (fun m : ℕ => orbit11Answer true (m+1) a h -
      ((1-value18R a h)*barrier18K (m+1)+bin18G (value18R a h))) atTop (𝓝 0)

theorem orders18_independent : Orders18Independent where
  support := by
    intro n hn a h p ha hh hp
    exact orders18_support ha hh hp
  endpoints := by
    intro n hn a upper ha
    exact ⟨run18_zero upper ha n,run18_flat upper ha n⟩
  highMin := by
    intro n hn a h ht hh
    exact orders18_P ht hh
  highMax := by
    intro n hn a h ht hh
    exact orders18_Q ht hh
  reversal := fun ha ht => orders18_reversal ha ht
  phase := by
    intro n hn h
    exact orders18_phase h
  critical := crown18_limit
  large := fun ha => orders18_eventual ha
  value := fun ha hh => value18_limit ha hh

end Selection
