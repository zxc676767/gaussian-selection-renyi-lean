import TriadFinal

/-! Log gaps and score values for an arbitrary number of middle labels. -/
noncomputable section
open Real
namespace Selection
variable {n : ℕ} {u c : Fin n → ℝ} {α h T η : ℝ} {i j : Fin n} {b p q x y : ℝ}

theorem profile_labels (hs : PriceSolution α h u c)
    (hi : i ∈ positiveSupport u) (hj : j ∈ positiveSupport u) (hne : i ≠ j)
    (hm : 0 < (middleLabels (positiveSupport u) i j).card) (hb : 0 < b)
    (hc : ∀ k ∈ positiveSupport u, c k = η + T*(u k)^(α-1))
    (hc0 : c i = 0) (hc1 : η + T*b^(α-1) = -x) (hc2 : c j = -(x+y))
    (h1 : u i = b*exp p)
    (h2 : ∀ k ∈ middleLabels (positiveSupport u) i j, u k = b)
    (h3 : u j = b*exp (-q)) :
    logGap (gaussianJ u c) x = p ∧
    logGap (gaussianJ u c) (x+y) - logGap (gaussianJ u c) x = q ∧
    deriv (gaussianJ u c) (c i) = u i*gaussianM u c 0 ∧
    (∀ k ∈ middleLabels (positiveSupport u) i j, u k = b ∧
      deriv (gaussianJ u c) (c k) = u k*gaussianM u c x) ∧
    deriv (gaussianJ u c) (c j) = u j*gaussianM u c (x+y) := by
  have hj' : j ∈ (positiveSupport u).erase i := Finset.mem_erase.mpr ⟨hne.symm,hj⟩
  have hmid (k : Fin n) (hk : k ∈ middleLabels (positiveSupport u) i j) :
      k ∈ positiveSupport u ∧ c k = -x := by
    have he := h2 k hk
    simp only [middleLabels,Finset.mem_erase] at hk
    exact ⟨hk.2.2,by rw [hc k hk.2.2,he,hc1]⟩
  have hd (k : Fin n) (hk : k ∈ positiveSupport u) (t : ℝ) (he : c k = -t) :
      deriv (gaussianJ u c) (c k) = u k*gaussianM u c t := by
    have hpos := mem_positiveSupport.mp hk
    rw [gaussianM,← he,← hs.mass k hpos,mul_comm (u k),div_mul_cancel₀ _ hpos.ne']
  have hpos : 0 < ((middleLabels (positiveSupport u) i j).card : ℝ) := by exact_mod_cast hm
  refine ⟨?_,single_endpoint_gap hs hj rfl hpos hb hc hc1 hc2 h2 h3,
    hd i hi 0 (by simpa using hc0),fun k hk => ⟨h2 k hk, hd k (hmid k hk).1 x (hmid k hk).2⟩,
    hd j (Finset.mem_of_mem_erase hj') (x+y) hc2⟩
  obtain ⟨k,hk⟩ := Finset.card_pos.mp hm
  have hh := hs.mass i (mem_positiveSupport.mp hi)
  have hmid' := hs.mass k (mem_positiveSupport.mp (hmid k hk).1)
  rw [hc0,h1] at hh
  rw [(hmid k hk).2,h2 k hk] at hmid'
  rw [logGap,← hh,← hmid',mul_div_cancel_left₀ _ hb.ne',log_exp]

end Selection

