import Run18SpreadPattern
import Run18SpreadExclude

/-! The full-support law is an available comparison at low entropy.
No existence assumption for a price path between multiplicities is used. -/
noncomputable section
open Real Set Filter
open scoped Topology
namespace Selection


variable {n m l : ℕ} {p q v : Fin n → ℝ} {i j k w : Fin n}
  {a h b E x z r u s t c d : ℝ}

theorem spread18_witness (hn : 3 ≤ n) (ha : 1 < a) (hh : h ∈ Ioo 0 (log 2)) :
    ∃ (q : Fin n → ℝ) (k w : Fin n), Law q ∧ entropy a q = h ∧
      TwoPattern q 1 (n-1) ∧ BandTest18Pair q a h k w := by
  obtain ⟨q,hq,_⟩ := list12_q_unique ha (show 1 < n by omega) (le_refl n) hh.1
    (lowends18_entropy hn hh).2
  obtain ⟨k,w,Q⟩ := bandtest18_choose hn hq.1.1 ha hq.1.2.1 hh
  exact ⟨q,k,w,hq.1.1,hq.1.2.1,hq.2,Q⟩

theorem spread18_bracket (hn : 3 ≤ n) (ha : 1 < a) (hh : h ∈ Ioo 0 (log 2)) :
    bandtest18K h ≤ bandtest18U n a h := by
  obtain ⟨_,_,_,_,_,_,Q⟩ := spread18_witness hn ha hh
  exact Q.bracket.1.trans Q.bracket.2

theorem spread18_full [NeZero n] (ha : 1 < a) (hn : 3 ≤ n)
    (hh : h ∈ Ioo 0 (log 2)) (hK : 10 ≤ bandtest18K h)
    (hE : regime18E n (bandtest18K h) ≤ 1/10) (hg : Spread18Test n a h)
    (ho : Orbit11Opt false a h p) (hc : (positiveMasses p).card ≤ 2) :
    TwoPattern p 1 (n-1) := by
  obtain ⟨i,j,H⟩ := bandtest18_choose hn ho.1 ha ho.2.1 hh
  obtain ⟨m,hm,hl,ht⟩ := H.spread18_pattern ho.1 hc
  rcases hl.eq_or_lt with he|hl
  · rwa [← he]
  obtain ⟨q,k,w,hq,hf,hu,Q⟩ := spread18_witness hn ha hh
  exact (spread18_exclude ha hn hh.2 hK hE hg hm hl (Nat.sub_le n 1)
    ho.1 ho.2.1 H ht hq hf Q hu ho.2.2).elim

end Selection
