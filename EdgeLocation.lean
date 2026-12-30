import EdgeClose

/-! A direct restriction on the original offsets, without choosing
multipliers or logarithmic gap parameters in the hypotheses. -/
noncomputable section
open Set Real
namespace Selection
variable {n : ℕ} [NeZero n] {u c : Fin n → ℝ} {α h : ℝ}
  {i j k : Fin n}

theorem PriceSolution.edge_location (hs : PriceSolution α h u c)
    (hal : 1.1 ≤ α) (hah : α ≤ 1.25)
    (hj : 0 < u j) (hjk : u j < u k) (hki : u k < u i)
    (hm : ∀ l, 0 < u l → l ≠ i → l ≠ j → u l = u k)
    (hmin : IsLocalMinOn gaussianWidth
      {r | Law r ∧ entropy α r = h ∧ positiveSupport r = positiveSupport u} u) :
    -c j < 10 ∧ (5 ≤ gaussianM u c (-c j) →
      4 ≤ (positiveSupport u).card ∧ -c j < 3.75) := by
  have ha : 1 < α := by linarith
  have hk := hj.trans hjk
  have hi := hk.trans hki
  have hji := hjk.trans hki
  have hki' : k ≠ i := fun h => hki.ne (congrArg u h)
  have hkj : k ≠ j := fun h => hjk.ne (congrArg u h.symm)
  have hji' : j ≠ i := fun h => hji.ne (congrArg u h)
  have hmid : k ∈ middleLabels (positiveSupport u) i j := by
    simp only [middleLabels,Finset.mem_erase]
    exact ⟨hkj,hki',mem_positiveSupport.mpr hk⟩
  obtain ⟨T,η,hT,hc⟩ := hs.price
  have htop : c i = 0 := by
    obtain ⟨l,hl,hl0⟩ := hs.top
    by_cases he : l = i
    · exact he ▸ hl0
    have hlu : u l < u i := by
      by_cases e : l = j
      · exact e.symm ▸ hji
      exact (hm l hl he e).trans_lt hki
    linarith only [hl0,hs.ordered ha hl hlu,(hc i hi).1]
  have h2 : ∀ l ∈ middleLabels (positiveSupport u) i j, u l = u k := by
    intro l hl
    simp only [middleLabels,Finset.mem_erase] at hl
    exact hm l (mem_positiveSupport.mp hl.2.2) hl.2.1 hl.1
  have h1 : u i = u k * exp (log (u i/u k)) := by
    rw [exp_log (div_pos hi hk),mul_div_cancel₀ _ hk.ne']
  have h3 : u j = u k * exp (-log (u k/u j)) := by
    rw [exp_neg,exp_log (div_pos hk hj),inv_div,mul_div_cancel₀ _ hk.ne']
  have hv : 5 ≤ gaussianM u c (-c j) →
      4 ≤ (positiveSupport u).card ∧ -c j < 3.75 := by
    intro h5
    by_contra! h
    have hg : 2 ≤ (middleLabels (positiveSupport u) i j).card → 3.75 ≤ -c j := by
      intro htwo
      have hg := grouped_diagonal (mem_positiveSupport.mpr hi) (mem_positiveSupport.mpr hj)
        hji'.symm (fun _ => 1) 1 1 1 rfl (fun _ _ => rfl) rfl
      simp only [Finset.sum_const,nsmul_eq_mul] at hg
      norm_num at hg
      apply h
      have htn : (2:ℝ) ≤ (middleLabels (positiveSupport u) i j).card := by exact_mod_cast htwo
      exact_mod_cast (show (4:ℝ) ≤ (positiveSupport u).card by linarith only [htn,hg])
    have hsum : -c k + (c k-c j) = -c j := by ring
    exact hs.edge_exclusion hal (by linarith)
      (fun l hl => (hc l (mem_positiveSupport.mp hl)).2) hT
      (mem_positiveSupport.mpr hi) (mem_positiveSupport.mpr hj) (Finset.card_pos.mpr ⟨k,hmid⟩)
      hk (log_pos ((one_lt_div hk).mpr hki)) (log_pos ((one_lt_div hj).mpr hjk))
      (show 0 < -c k by linarith only [htop,hs.ordered ha hk hki])
      (sub_pos.mpr (hs.ordered ha hj hjk)) htop (by rw [neg_neg];exact (hc k hk).2.symm)
      (by rw [hsum,neg_neg]) h1 h2 h3 (by rw [hsum];exact h5) (by rw [hsum];exact hg) hmin
  refine ⟨?_,hv⟩
  by_contra! hh
  linarith only [(hv (by linarith only [hh,hs.half_gap (-c j)])).2,hh]

end Selection
