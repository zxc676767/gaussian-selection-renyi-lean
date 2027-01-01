import Run18RelayEnds
import Run18RelayCross

/-! A marked reversal ends at a uniform law that is the sole winning
shape. The selected earlier width may change upon adding a label. -/
noncomputable section
open Real Set Filter
open scoped Topology
namespace Selection


def Relay18Mark (n : ℕ) [NeZero n] (α : ℝ) (k : ℕ) :=
  2 ≤ k ∧ k < n ∧ orbit12Cut n k (orbit11UniformWidth k) < α ∧
    ∃ w ∈ Ico 0 (orbit11UniformWidth k), α < orbit12Cut n k w

variable {n k : ℕ} [NeZero n] {α : ℝ}

theorem Relay18Mark.jump (h : Relay18Mark n α k) (ha : 1 < α) (s : Bool) :
    Jump18Reversal s n α := by
  obtain ⟨hk,hn,ht,w,hw,hm⟩ := h
  refine (relay18_cross s ha).mpr ⟨k,hk,hn,w,_,hw.1,hw.2,le_rfl,?_⟩
  cases s
  · exact ⟨hm.le,ht.le⟩
  exact ⟨hm,ht⟩

theorem Relay18Mark.transfer (h : Relay18Mark n α k) (ha : 1 < α)
    (ht : orbit12Cut (n+1) n (orbit11UniformWidth n) < α) :
    ∃ j, (j=k ∨ j=n) ∧ Relay18Mark (n+1) α j := by
  obtain ⟨hk,hn,he,w,hw,hm⟩ := h
  have hk' : 0 < k := by omega
  have h₁ := (relay18_above ha hk' hn.le ⟨hw.1,hw.2.le⟩).mpr hm
  have h₂ := (relay18_only ha hk' hn.le).mpr he
  have h₃ := (relay18_only ha (NeZero.pos n) (Nat.le_succ n)).mpr ht
  obtain ⟨j,hj,ho,v,hv,hp⟩ := lemma67 ha hk' hn hw h₁ h₂ h₃
  have hj' : 0 < j := by omega
  have hd : j ≤ n+1 := by omega
  exact ⟨j,hj,by omega,by omega,(relay18_only ha hj' hd).mp ho,v,hv,
    (relay18_above ha hj' hd ⟨hv.1,hv.2.le⟩).mp hp⟩

end Selection
