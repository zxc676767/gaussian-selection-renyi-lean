import Run18PolyFinal
import TwoLevelGrid
import Orbit12Order

/-! Two equivalent formulations of all-level optimality of the
one-leader candidate. The inverse formulation has fixed test laws. -/
noncomputable section
open Real Set Filter
open scoped Topology
namespace Selection


def Ray18Valid (n : ℕ) [NeZero n] (a : ℝ) : Prop :=
  ∀ p : Fin n → ℝ, Law p → TwoPattern p 1 (n-1) →
    Orbit12Winner true a (gaussianWidth p) p

def Ray18All (n : ℕ) [NeZero n] (a : ℝ) : Prop :=
  ∀ h ∈ Ioo 0 (log n), ∃ p : Fin n → ℝ, Orbit11Opt true a h p ∧ TwoPattern p 1 (n-1)

variable {n : ℕ} [NeZero n] {p : Fin n → ℝ} {a h : ℝ}

omit [NeZero n] in
theorem ray18_realize (ha : 1 < a) (hh : h ∈ Ioo 0 (log n)) :
    ∃ p : Fin n → ℝ, Law p ∧ entropy a p = h ∧ TwoPattern p 1 (n-1) := by
  have hn : (1:ℝ) < n := (log_pos_iff (Nat.cast_nonneg n)).mp (hh.1.trans hh.2)
  have h₁ : 1 < n := by exact_mod_cast hn
  have hi : twoIndex n h (1,n) := ⟨Nat.zero_lt_one,h₁.le,le_rfl,
    Or.inr ⟨by simpa only [Nat.cast_one,log_one] using hh.1,hh.2⟩⟩
  obtain ⟨q,⟨hq,ht⟩,_⟩ := twoIndex_realized ha hi
  exact ⟨q,hq.1,hq.2.1,ht⟩

omit [NeZero n] in
theorem ray18_interior (hn : 1 < n) (ha : 1 < a) (hp : Law p)
    (ht : TwoPattern p 1 (n-1)) : entropy a p ∈ Ioo 0 (log n) := by
  have hi := twoIndex_of_pattern ha hp rfl ht (by decide)
  change twoIndex n (entropy a p) (1,1+(n-1)) at hi
  rw [show 1+(n-1)=n by omega] at hi
  have hh := hi.2.2.2.resolve_left fun h => hn.ne h.1
  simpa only [Nat.cast_one,log_one,mem_Ioo] using hh

theorem ray18_valid (hn : 1 < n) (ha : 1 < a) :
    Ray18Valid n a ↔ Ray18All n a := by
  constructor
  · intro hq t ht
    obtain ⟨p,hp,he,h⟩ := ray18_realize ha ht
    exact ⟨p,he ▸ ((orbit12_dual ha).mp (hq p hp h)).2,h⟩
  intro hq p hp ht
  obtain ⟨q,ho,h⟩ := hq _ (ray18_interior hn ha hp ht)
  obtain ⟨i,hi⟩ := (full18_model ha hp rfl ht hn).2.2
  obtain ⟨j,hj⟩ := (full18_model ha ho.1 ho.2.1 h hn).2.2
  have he : p = q ∘ Equiv.swap j i := by
    rw [hj,← full18_swap]
    exact hi
  refine (orbit12_dual ha).mpr ⟨rfl,?_⟩
  have hu := tail18_permute ho (Equiv.swap j i)
  rwa [← he] at hu

end Selection
