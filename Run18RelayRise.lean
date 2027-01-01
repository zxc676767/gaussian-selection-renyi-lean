import Run18RelayChain
import Run18RelaySplit
import Grow18Cuts

/-! Before a value below the terminal height, all earlier values
must be smaller. This formulation includes horizontal tangencies. -/
noncomputable section
open Real Set Filter
open scoped Topology
namespace Selection


def Relay18Rise (n : ℕ) : Prop :=
  ∀ u v, 0 ≤ u → u < v → v ≤ orbit11UniformWidth n →
    orbit12Cut (n+1) n v < relay18End n →
    orbit12Cut (n+1) n u < orbit12Cut (n+1) n v

variable {n : ℕ} {α : ℝ} {s : Bool}

theorem Relay18Rise.lower (h : Relay18Rise n)
    (hc : Relay18Cross s (n+1) n α) : Orbit12Rel s (relay18End n) α := by
  obtain ⟨u,v,hu,hv,hw,h1,h2⟩ := hc
  have he : relay18End n ≤ orbit12Cut (n+1) n v := by
    by_contra! ht
    have hl := h u v hu hv hw ht
    cases s
    · exact hl.not_le (le_trans h2 h1)
    exact hl.not_le (lt_trans h2 h1).le
  exact h2.left he

theorem relay18_rise_iff (hn : 2 ≤ n) :
    Relay18Rise n ↔ ∀ a ∈ Ioo 1 (relay18End n), ¬ Relay18Cross false (n+1) n a := by
  constructor
  · intro h a ha hc
    exact ha.2.not_le (h.lower hc)
  intro h u v hu hv hw ht
  have hk : 0 < n := by omega
  have ha := (grow18_cut hk (Nat.lt_succ_self n) ⟨hu.trans_lt hv,hw⟩).1
  exact lt_of_not_ge fun hle => h _ ⟨ha,ht⟩ ⟨u,v,hu,hv,hw,hle,le_rfl⟩

theorem relay18_necessary (hn : 2 ≤ n)
    (h : ∀ a ∈ Ioo 1 (relay18End n), ¬ Jump18Reversal false (n+1) a) :
    Relay18Rise n := by
  apply (relay18_rise_iff hn).mpr
  intro a ha hc
  exact h a ha (relay18_from_last false ha.1 hn hc)

end Selection
