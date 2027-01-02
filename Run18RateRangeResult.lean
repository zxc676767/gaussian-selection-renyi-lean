import Run18RateRangeBase

/-! For a fixed adjacent pair at small order excess there is just one possible coexistence entropy. Its dimensions form an initial interval. Beyond a finite last dimension every winner at this entropy must exceed that dimension in support. -/
noncomputable section
open Real Set Filter
open scoped Topology
namespace Selection

variable {ι : Type*} {F : Filter ι} {b : ι → ℝ} {u h x t y m s : ℝ}

variable {n : ℕ} {p : Fin (n+1) → ℝ} {j : Fin (n+1)}

variable {r g f : ι → ℝ} {N : ι → ℕ}

variable {a ε : ℝ} {l : ℕ}

theorem raterange18_result (k : ℕ) :
    ∀ᶠ u : ℝ in 𝓝[>] 0,
      (∀ n ≥ k+2, ∀ h : ℝ, rateuniversal18Tie n k u h ↔ h = rateuniversal18H k u) ∨
      ∃ d ≥ k+2, (∀ n ≥ k+2, ∀ h : ℝ,
        rateuniversal18Tie n k u h ↔ h = rateuniversal18H k u ∧ n ≤ d) ∧
        ∀ n > d, ∀ l ∈ trsupp18Sizes n u (rateuniversal18H k u), d+1 < l := by
  classical
  filter_upwards [self_mem_nhdsWithin,rateuniversal18_unique k,rateuniversal18_result k]
    with u hu he ht
  let H := rateuniversal18H k u
  by_cases hs : ∃ n, k+2 ≤ n ∧ ¬ rateuniversal18Tie n k u H
  · right
    let b := Nat.find hs
    have hb : k+2 ≤ b ∧ ¬ rateuniversal18Tie b k u H := Nat.find_spec hs
    have hlt : k+2 < b := hb.1.lt_of_ne (by
      intro h
      apply hb.2
      rw [← h]
      exact ht.1)
    have hlo (n : ℕ) (hn : k+2 ≤ n) (hn' : n < b) : rateuniversal18Tie n k u H :=
      Classical.byContradiction fun h => (Nat.find_min hs hn') ⟨hn,h⟩
    have hhi (n : ℕ) (hn : b ≤ n) : ¬ rateuniversal18Tie n k u H :=
      fun h => hb.2 (raterange18_between hu hb.1 hn h)
    refine ⟨b-1,by omega,?_,?_⟩
    · intro n hn h
      constructor
      · intro hw
        have hz := (he h).mp ⟨n,hw⟩
        subst h
        have : ¬ b ≤ n := fun hh => hhi n hh hw
        exact ⟨rfl,by omega⟩
      rintro ⟨rfl,hh⟩
      exact hlo n hn (by omega)
    intro n hn
    exact raterange18_jump hu hn.le (hlo (b-1) (by omega) (by omega)) (hhi n (by omega))
  left
  intro n hn h
  refine ⟨fun hw => (he h).mp ⟨n,hw⟩,?_⟩
  rintro rfl
  exact Classical.byContradiction fun h => hs ⟨n,hn,h⟩

end Selection
