import WidthDual
import NoTies

/-! A measurable strict winner on the support, with a fixed default on ties. -/
noncomputable section
open MeasureTheory Filter
open scoped Topology
namespace Selection
variable {Ω : Type*} [MeasurableSpace Ω] {n : ℕ} [NeZero n]
  {μ : Measure Ω} {Z : Fin n → Ω → ℝ}
  {p x : Fin n → ℝ} {r : Fin n → Fin n} {i j : Fin n}

def Wins (p x : Fin n → ℝ) (i : Fin n) : Prop :=
  0 < p i ∧ ∀ j, 0 < p j → j ≠ i → x j < x i

omit [NeZero n] in
theorem Wins.unique (hi : Wins p x i) (hj : Wins p x j) : i = j := by
  by_contra h
  exact lt_asymm (hi.2 j hj.1 (Ne.symm h)) (hj.2 i hi.1 h)

theorem Wins.top (hr : Active p r) (hi : Wins p x i) :
    topValue (fun j => x (r j)) = x i := by
  apply le_antisymm
  · apply topValue_le
    intro j
    by_cases h : r j = i
    · exact le_of_eq (congrArg x h)
    exact (hi.2 (r j) (hr.1 j) h).le
  · have h := le_topValue (fun j => x (r j)) i
    simpa only [hr.2 i hi.1] using h

open Classical in
def champ (p x : Fin n → ℝ) : Fin n :=
  if h : ∃ i, Wins p x i then h.choose else 0


theorem champ_wins (hr : Active p r) (hx : Function.Injective x) :
    Wins p x (champ p x) := by
  obtain ⟨i, hi⟩ := topValue_attained (fun j => x (r j))
  have h : ∃ k, Wins p x k := by
    refine ⟨r i, hr.1 i, ?_⟩
    intro j hj hne
    have ht := le_topValue (fun k => x (r k)) j
    rw [hr.2 j hj, ← hi] at ht
    exact lt_of_le_of_ne ht (hx.ne hne)
  rw [champ, dif_pos h]
  exact h.choose_spec

theorem champ_eq_iff : champ p x = i ↔ Wins p x i ∨ (¬(∃ j, Wins p x j)) ∧ 0 = i := by
  by_cases h : ∃ j, Wins p x j
  · rw [champ, dif_pos h]
    exact ⟨fun he => .inl (he ▸ h.choose_spec),
      fun ho => ho.elim h.choose_spec.unique (fun he => (he.1 h).elim)⟩
  · rw [champ, dif_neg h]
    exact ⟨fun he => .inr ⟨h, he⟩, fun ho => ho.elim (fun hi => (h ⟨_, hi⟩).elim) And.right⟩

def rule (p : Fin n → ℝ) (Z : Fin n → Ω → ℝ) (c : Fin n → ℝ) (ω : Ω) :=
  champ p (fun i => Z i ω + c i)

theorem rule_wins (ht : TieFree μ Z) (hr : Active p r) (c : Fin n → ℝ) :
    ∀ᵐ ω ∂μ, Wins p (fun i => Z i ω + c i) (rule p Z c ω) :=
  (ht c).mono fun _ hx => champ_wins hr hx


omit [NeZero n] in
theorem wins_measurable (hm : ∀ i, Measurable (Z i)) (p c : Fin n → ℝ) (i : Fin n) :
    MeasurableSet {ω | Wins p (fun j => Z j ω + c j) i} := by
  simp only [Wins, Set.setOf_and, Set.setOf_forall]
  refine (MeasurableSet.const _).inter (MeasurableSet.iInter fun j =>
    MeasurableSet.iInter fun _ => MeasurableSet.iInter fun _ => ?_)
  exact measurableSet_lt ((hm j).add measurable_const) ((hm i).add measurable_const)

theorem rule_measurable (hm : ∀ i, Measurable (Z i)) (p c : Fin n → ℝ) :
    Measurable (rule p Z c) := by
  apply measurable_to_countable
  intro y
  let i := rule p Z c y
  change MeasurableSet {ω | champ p (fun j => Z j ω + c j) = i}
  have he (P : Ω → Prop) : {a | ¬P a} = {a | P a}ᶜ := rfl
  simp only [champ_eq_iff, Set.setOf_or, Set.setOf_and, he, Set.setOf_exists]
  exact (wins_measurable hm p c i).union
    ((MeasurableSet.iUnion (wins_measurable hm p c)).compl.inter (MeasurableSet.const _))

end Selection
