import Run18RelayMark

/-! Iteration without assumptions on the shape of intermediate cuts.
A witness either survives or restarts at one of the added endpoints. -/
noncomputable section
open Real Set Filter
open scoped Topology
namespace Selection


def relay18End (d : ℕ) := orbit12Cut (d+1) d (orbit11UniformWidth d)

variable {n k d : ℕ} [NeZero n] [NeZero d] {α : ℝ}

theorem Relay18Mark.chain (h : Relay18Mark n α k) (ha : 1 < α)
    (hd : n ≤ d) (ht : ∀ i ∈ Ico n d, relay18End i < α) :
    ∃ j, (j = k ∨ j ∈ Ico n d) ∧ Relay18Mark d α j := by
  suffices H : ∀ t, n ≤ t → ∀ hz : NeZero t, (∀ i ∈ Ico n t, relay18End i < α) →
      ∃ j, (j = k ∨ j ∈ Ico n t) ∧ @Relay18Mark t hz α j from H d hd inferInstance ht
  intro t ht'
  induction t,ht' using Nat.le_induction with
  | base => exact fun _ _ => ⟨k,Or.inl rfl,h⟩
  | succ d hd ih =>
    intro hz ht
    letI : NeZero d := ⟨((NeZero.pos n).trans_le hd).ne'⟩
    obtain ⟨j,hj,hw⟩ := ih inferInstance (fun i hi => ht i ⟨hi.1,hi.2.trans (Nat.lt_succ_self _)⟩)
    obtain ⟨l,hl,hm⟩ := hw.transfer ha (ht d ⟨hd,Nat.lt_succ_self _⟩)
    refine ⟨l,?_,hm⟩
    rcases hl with rfl|rfl
    · exact hj.imp_right fun x => ⟨x.1,x.2.trans (Nat.lt_succ_self _)⟩
    exact Or.inr ⟨hd,Nat.lt_succ_self _⟩

theorem relay18_chain (h : Relay18Mark n α k) (ha : 1 < α)
    (hd : n ≤ d) (ht : ∀ i ∈ Ico n d, relay18End i < α) :
    Jump18Reversal true d α ∧ Jump18Reversal false d α := by
  obtain ⟨_,_,hm⟩ := h.chain ha hd ht
  exact ⟨hm.jump ha true,hm.jump ha false⟩

end Selection
