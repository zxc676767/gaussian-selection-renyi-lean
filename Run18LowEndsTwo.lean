import Run18BandTestChoose
import Orbit11Rows

/-! The two possible two-level multiplicities, with and without full support. -/
noncomputable section
open Real Set Filter
open scoped Topology
namespace Selection


variable {n : ℕ} {p v : Fin n → ℝ} {i j k : Fin n} {a h x u T η : ℝ}

theorem BandTest18Pair.two_min (H : BandTest18Pair p a h i j) (hp : Law p)
    (hi : ∀ r, p r = p i → r = i) (hj : ∀ r, p r = p j → r = j)
    (ht : ∀ r, r ≠ i → 0 < p r → p r = p j) :
    TwoPattern p 1 1 := by
  refine ⟨p i,p j,H.pos,H.lt,orbit11_class_one ⟨i,rfl,hi⟩,
    orbit11_class_one ⟨j,rfl,hj⟩,?_⟩
  intro k
  by_cases he : k = i
  · exact Or.inl (congrArg p he)
  exact Or.inr ((hp.1 k).eq_or_lt.elim (fun e => Or.inr e.symm)
    (fun hk => Or.inl (ht k he hk)))

theorem BandTest18Pair.two_max (H : BandTest18Pair p a h i j) (hp : ∀ r, 0 < p r)
    (hi : ∀ r, p r = p i → r = i)
    (ht : ∀ r, r ≠ i → 0 < p r → p r = p j) :
    TwoPattern p 1 (n-1) := by
  have hc : massClass p (p j) = Finset.univ.erase i := by
    ext r
    rw [mem_massClass,Finset.mem_erase]
    exact ⟨fun he => ⟨fun e => H.lt.ne (he.symm.trans (congrArg p e)),Finset.mem_univ _⟩,
      fun h => ht r h.1 (hp r)⟩
  refine ⟨p i,p j,H.pos,H.lt,orbit11_class_one ⟨i,rfl,hi⟩,by simp [hc],?_⟩
  intro k
  by_cases he : k = i
  · exact Or.inl (congrArg p he)
  exact Or.inr (Or.inl (ht k he (hp k)))

end Selection
