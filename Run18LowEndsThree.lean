import Run18LowEndsThird

/-! Exact multiplicities, including n = 3. -/
noncomputable section
open Real Set Filter
open scoped Topology
namespace Selection


variable {n : ℕ} {p v : Fin n → ℝ} {i j k : Fin n} {a h x u T η : ℝ}

theorem BandTest18Pair.three (H : BandTest18Pair p a h i j)
    (hn : 3 ≤ n) (hp : ∀ i, 0 < p i) (hc : (positiveMasses p).card ≤ 3)
    (hi : ∀ r, p r = p i → r = i) (hj : ∀ r, p r = p j → r = j) :
    ∃ z, Orbit11Levels p 1 1 (n-2) (p i) (p j) z := by
  have hm : 0 < n-2 := by omega
  obtain ⟨k,hk⟩ := Finset.card_pos.mp (hm.trans_eq H.remaining.symm)
  obtain ⟨hne,hr⟩ := Finset.mem_erase.mp hk
  have hl := (H.rest k (Finset.mem_erase.mp hr).1).lt_of_ne (fun he => hne (hj k he))
  have hv := lowends18_cover hp hc hl H.lt
  refine ⟨p k,hp k,hl,H.lt,by decide,hm,orbit11_class_one ⟨i,rfl,hi⟩,
    orbit11_class_one ⟨j,rfl,hj⟩,?_,hv⟩
  suffices massClass p (p k) = (Finset.univ.erase i).erase j by rw [this,H.remaining]
  ext r
  rw [mem_massClass,Finset.mem_erase,Finset.mem_erase]
  constructor
  · intro h
    refine ⟨fun e => hl.ne (h.symm.trans (congrArg p e)),?_,Finset.mem_univ _⟩
    exact fun e => (hl.trans H.lt).ne (h.symm.trans (congrArg p e))
  rintro ⟨hrj,hri,_⟩
  rcases hv r with h|h|h|h
  · exact (hri (hi r h)).elim
  · exact (hrj (hj r h)).elim
  · exact h
  exact ((hp r).ne' h).elim

end Selection
