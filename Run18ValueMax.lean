import Run18PolyFinal
import Orbit11Quadrature

/-! The maximizer on the explicit dimension range has the required two
multiplicities. The value is the original extremal value, including labels. -/
noncomputable section
open Real Set
namespace Selection

variable {n : ℕ} [NeZero n] {a h : ℝ}

theorem value18_pattern (hn : 1 < n) (hr : Peak18Exact n a h)
    (p : Fin n → ℝ) (hp : Orbit11Opt true a h p) :
    TwoPattern p 1 (n-1) := by
  obtain ⟨hl,hu,hs,_⟩ := hr
  have hm : 0 < (↑(n-1 : ℕ) : ℝ) := Nat.cast_pos.mpr (by omega)
  have hi : p ∈ range (full18Law n a h) := by rw [←hs]; exact hp
  obtain ⟨i,rfl⟩ := hi
  let x := full18Head 1 (n-1) a h
  let y := (1-x)/(↑(n-1 : ℕ) : ℝ)
  have hy : y < x := by
    apply (div_lt_iff₀ hm).mpr
    have ht := (div_lt_iff₀ (Nat.cast_pos.mpr (NeZero.pos n))).mp hl
    rw [Nat.cast_sub (by omega : 1 ≤ n),Nat.cast_one]
    dsimp only [x]
    linarith only [ht]
  have hb : massClass (full18Law n a h i) x = {i} := by
    ext j
    by_cases hj : j = i
    · simp [mem_massClass,full18Law,x,hj]
    rw [mem_massClass,full18Law,if_neg hj,Finset.mem_singleton]
    exact iff_of_false hy.ne hj
  have hc : massClass (full18Law n a h i) y = Finset.univ.erase i := by
    ext j
    rw [mem_massClass,full18Law,Finset.mem_erase]
    by_cases hj : j = i
    · rw [if_pos hj]
      exact iff_of_false hy.ne' (fun h => h.1 hj)
    rw [if_neg hj]
    exact iff_of_true rfl ⟨hj,Finset.mem_univ _⟩
  refine ⟨x,y,div_pos (sub_pos.mpr hu) hm,hy,by rw [hb,Finset.card_singleton],
    by rw [hc,Finset.card_erase_of_mem (Finset.mem_univ _),Finset.card_univ,Fintype.card_fin],?_⟩
  intro j
  rw [full18Law]
  split
  · exact Or.inl rfl
  exact Or.inr (Or.inl rfl)

theorem value18_maximizer (hn : 1 < n) (ha : 1 < a) (hh : h ∈ Ioo 0 (log n))
    (hd : 0.92 ≤ (a-1)^2 * log n) :
    ∃ (p : Fin n → ℝ) (b c : ℝ), Law p ∧ TwoMass p 1 (n-1) b c ∧
      TwoRoot 1 (n-1) a h b ∧ orbit11Answer true n a h = gaussianWidth p := by
  obtain ⟨p,hp⟩ := orbit12_achieved (n := n) true ha (Ioo_subset_Icc_self hh)
  obtain ⟨b,c,ht⟩ := value18_pattern hn (poly18_all ha hd h hh) p hp
  obtain ⟨z,hz,hb,_⟩ := ht.root (by decide) (by omega) ha hp.1 hp.2.1
  simp only [Nat.cast_one,div_one] at hb
  exact ⟨p,b,c,hp.1,ht,hb.symm ▸ hz,orbit11_max_answer ha hp.1 hp.2.1 hp.2.2⟩

end Selection
