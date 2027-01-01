import Run18RelayRise

/-! One induction step. The cutoff and the ceiling use absolute
orders. The initialization is explicit in the hypotheses. -/
noncomputable section
open Real Set Filter
open scoped Topology
namespace Selection


def Relay18Rule (n : ℕ) [NeZero n] (b c : ℝ) : Prop :=
  ∀ a ∈ Ioo 1 c,
    (∀ s, Jump18Reversal s n a ↔ Orbit12Rel s b a) ∧
    (b < a → ∃ k, Relay18Mark n a k)

def Relay18Test (n : ℕ) (b : ℝ) : Prop :=
  relay18End n < b ∧ Relay18Rise n ∧
    ∃ u ∈ Icc (0:ℝ) (orbit11UniformWidth n), b < orbit12Cut (n+1) n u

variable {n : ℕ} [NeZero n] {b c a : ℝ}

omit [NeZero n] in
theorem Relay18Test.peak (h : Relay18Test n b) :
    ∃ u ∈ Ico (0:ℝ) (orbit11UniformWidth n), b < orbit12Cut (n+1) n u := by
  obtain ⟨he,_,u,hu,ht⟩ := h
  refine ⟨u,⟨hu.1,hu.2.lt_of_ne ?_⟩,ht⟩
  intro heq
  rw [heq] at ht
  exact ht.asymm he

theorem Relay18Rule.next_mark (h : Relay18Rule n b c) (hn : 2 ≤ n)
    (ht : Relay18Test n b) (ha : a ∈ Ioo 1 c) (he : relay18End n < a) :
    ∃ k, Relay18Mark (n+1) a k := by
  rcases le_or_gt a b with hl|hl
  · obtain ⟨u,hu,hh⟩ := ht.peak
    exact ⟨n,hn,Nat.lt_succ_self n,he,u,hu,hl.trans_lt hh⟩
  obtain ⟨_,hs⟩ := (h a ha).2 hl
  obtain ⟨j,_,hj⟩ := hs.transfer ha.1 he
  exact ⟨j,hj⟩

theorem Relay18Rule.step (h : Relay18Rule n b c) (hn : 2 ≤ n)
    (ht : Relay18Test n b) : Relay18Rule (n+1) (relay18End n) c := by
  intro a ha
  refine ⟨fun s => ⟨?_,?_⟩,h.next_mark hn ht ha⟩
  · intro hr
    rcases relay18_last ha.1 hr with old|last
    · exact (((h a ha).1 s).mp old).left ht.1.le
    exact ht.2.1.lower last
  intro he
  by_cases hx : relay18End n < a
  · obtain ⟨_,hm⟩ := h.next_mark hn ht ha hx
    exact hm.jump ha.1 s
  obtain ⟨u,hu,hb⟩ := ht.peak
  have hu' := ((le_of_not_gt hx).trans_lt ht.1).trans hb
  refine relay18_from_last s ha.1 hn ⟨u,_,hu.1,hu.2,le_rfl,?_,he⟩
  cases s
  · exact hu'.le
  exact hu'

end Selection
