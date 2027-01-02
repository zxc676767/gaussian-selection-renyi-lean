import Run18BandTestChoose
import TwoLevelBlocks

/-! Recover the two blocks from the leading pair on any active face. -/
noncomputable section
open Real Set Filter
open scoped Topology
namespace Selection


variable {n m l : ℕ} {p q c v : Fin n → ℝ} {i j k : Fin n} {a h x y : ℝ}

theorem BandTest18Pair.offer18_class (H : BandTest18Pair p a h i j)
    (ht : TwoPattern p 1 m) :
    (positiveSupport p).card = 1+m ∧ ∀ k, k ≠ i → 0 < p k → p k = p j := by
  obtain ⟨b,d,hb⟩ := ht
  obtain ⟨u,hu⟩ := Finset.card_eq_one.mp hb.2.2.1
  have he (k) : p k = b ↔ k = u := by rw [← mem_massClass,hu,Finset.mem_singleton]
  have heu := (he u).mpr rfl
  have hui : u = i := by
    by_contra hne
    have hu' := heu.symm.trans_le (H.rest u hne)
    have hi := H.pos.trans H.lt
    rcases hb.2.2.2.2 i with h|h|h
    · exact H.lt.not_le (h.trans_le hu')
    · exact H.lt.not_le ((h.trans_lt hb.2.1).le.trans hu')
    exact hi.ne' h
  have hd (k) (hne : k ≠ i) (hk : 0 < p k) : p k = d := by
    rcases hb.2.2.2.2 k with e|e|e
    · exact (hne (((he k).mp e).trans hui)).elim
    · exact e
    exact (hk.ne' e).elim
  have hj := hd j (fun e => H.lt.ne (congrArg p e)) H.pos
  exact ⟨hb.support_card,fun k hne hk => (hd k hne hk).trans hj.symm⟩

end Selection
