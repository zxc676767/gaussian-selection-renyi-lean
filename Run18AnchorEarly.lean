import Run18AnchorBlock
import Run18AnchorCriterion

/-! The universal negative-sign requirements reduce to an ordering
of low values. An ordinary reversal exactly at the terminal height
requires a second contact. -/
noncomputable section
open Real Set Filter
open scoped Topology
namespace Selection


def Anchor18Rise (n : ℕ) (c : ℝ) : Prop :=
  ∀ k, 2 ≤ k → k ≤ n → ∀ u v, 0 ≤ u → u < v → v ≤ orbit11UniformWidth k →
    orbit12Cut (n+1) k v < min c (relay18End n) →
    orbit12Cut (n+1) k u < orbit12Cut (n+1) k v

def Anchor18Contact (n : ℕ) : Prop :=
  ∃ k, 2 ≤ k ∧ k ≤ n ∧ ∃ u v, 0 ≤ u ∧ u < v ∧ v ≤ orbit11UniformWidth k ∧
    relay18End n ≤ orbit12Cut (n+1) k u ∧ orbit12Cut (n+1) k v = relay18End n

variable {n : ℕ} {c a : ℝ}

theorem anchor18_end (hn : 2 ≤ n) : 1 < relay18End n := by
  letI : NeZero n := ⟨by omega⟩
  have hp : 0 < n := by omega
  have hw : 0 < orbit11UniformWidth n :=
    (relay18_width (by decide : 0 < 1) (show 1 ≤ n from hp)).trans_lt
      (orbit12_uniform_lt (by decide) (by omega : 1 < n))
  exact (grow18_cut hp (Nat.lt_succ_self n) ⟨hw,le_rfl⟩).1

theorem anchor18_early (h : ∀ a ∈ Ioo 1 c, Anchor18Check n a) :
    Anchor18Rise n c := by
  intro k hk hd u v hu hv hw hs
  have hl := (grow18_cut (by omega : 0 < k) (Nat.lt_succ_of_le hd)
    ⟨hu.trans_lt hv,hw⟩).1
  obtain ⟨hx,hy⟩ := lt_min_iff.mp hs
  exact lt_of_not_ge fun hm => (h _ ⟨hl,hx⟩).1 hy ((relay18_cross false hl).mpr
    ⟨k,hk,Nat.lt_succ_of_le hd,u,v,hu,hv,hw,hm,le_rfl⟩)

theorem Anchor18Rise.low (h : Anchor18Rise n c) (ha : 1 < a) (hc : a < c)
    (hl : a < relay18End n) : ¬ Jump18Reversal false (n+1) a := by
  intro hr
  obtain ⟨k,hk,hn,u,v,hu,hv,hw,he,ht⟩ := (relay18_cross false ha).mp hr
  change orbit12Cut (n+1) k v ≤ a at ht
  exact (h k hk (Nat.le_of_lt_succ hn) u v hu hv hw
    (ht.trans_lt (lt_min hc hl))).not_le (ht.trans he)

theorem Anchor18Rise.weak (h : Anchor18Rise n c) (ha : 1 < a) (hc : a < c)
    (hl : a ≤ relay18End n) : ¬ Jump18Reversal true (n+1) a := by
  intro hr
  obtain ⟨k,hk,hn,u,v,hu,hv,hw,he,ht⟩ := (relay18_cross true ha).mp hr
  change orbit12Cut (n+1) k v < a at ht
  exact (h k hk (Nat.le_of_lt_succ hn) u v hu hv hw
    (lt_min (ht.trans hc) (ht.trans_le hl))).asymm (ht.trans he)

end Selection
