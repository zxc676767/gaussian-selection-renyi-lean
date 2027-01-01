import Run18AnchorRule
import Run18EnvelopeTie

/-! A strict run starts when the terminal difference becomes positive
and was nonpositive one dimension earlier, or at dimension three.
The variables a and n refer to order and old dimension. -/
noncomputable section
open Real Set Filter
open scoped Topology
namespace Selection


def Anchor18Start (n : ℕ) (a : ℝ) :=
  relay18End n < a ∧ (n = 2 ∨ a ≤ relay18End (n-1))

def Anchor18Test (n : ℕ) (a : ℝ) :=
  Anchor18Start n a → a < 1+envelope18Peak n

variable {n : ℕ} {a b : ℝ}

theorem anchor18_rule (hb : 0 < b) (hn : 2 ≤ n) :
    Terminal18Good n b ↔
      (Jump18Reversal false (n+1) (1+b) ↔ relay18End n ≤ 1+b) ∧
      (Jump18Reversal true (n+1) (1+b) ↔ relay18End n < 1+b) := by
  letI : NeZero n := ⟨by omega⟩
  have ha : 1 < 1+b := by linarith only [hb]
  rw [Terminal18Good,anchor18_nonneg ha hn,(anchor18_signs ha hn).2.2]

theorem anchor18_mark (hn : 2 ≤ n) (he : relay18End n < a) :
    Relay18Mark (n+1) a n ↔ a < 1+envelope18Peak n := by
  obtain ⟨w,hw,hm,hu⟩ := envelope18_peak hn
  constructor
  · rintro ⟨_,_,_,v,hv,ht⟩
    exact ht.trans_le (hu v ⟨hv.1,hv.2.le⟩)
  intro hh
  have ht := hh.trans_eq hm.symm
  have hw' : w < orbit11UniformWidth n := by
    refine hw.2.lt_of_ne ?_
    intro h
    rw [h] at ht
    exact ht.asymm he
  exact ⟨hn,Nat.lt_succ_self n,he,w,⟨hw.1,hw'⟩,ht⟩

theorem anchor18_first [NeZero n] (ha : 1 < a) (hn : 2 ≤ n)
    (he : relay18End n < a) (hp : ¬ Jump18Reversal true n a) :
    Jump18Reversal true (n+1) a ↔ a < 1+envelope18Peak n := by
  rw [←anchor18_mark hn he]
  constructor
  · intro h
    exact ⟨hn,Nat.lt_succ_self n,he,relay18_peak_necessary ha hp h⟩
  exact fun h => h.jump ha true

end Selection
