import Run18BandTestInput

/-! Selection of an ordered pair even for a minimizer on a proper face. -/
noncomputable section
open Real Set Filter
open scoped Topology
namespace Selection


variable {n : ℕ} {p v : Fin n → ℝ} {i j k : Fin n} {a h x u T η : ℝ}

structure BandTest18Pair (p : Fin n → ℝ) (a h : ℝ) (i j : Fin n) : Prop where
  pos : 0 < p j
  lt : p j < p i
  rest : ∀ k, k ≠ i → p k ≤ p j
  bracket : log (p i/p j) ∈ Icc (bandtest18K h) (bandtest18U n a h)

theorem bandtest18_choose (hn : 3 ≤ n) (hp : Law p) (ha : 1 < a)
    (he : entropy a p = h) (hh : h ∈ Ioo 0 (log 2)) :
    ∃ i j, BandTest18Pair p a h i j := by
  obtain ⟨i,hi,hmax⟩ := Finset.exists_max_image (positiveSupport p) p
    (Finset.card_pos.mp (support_pos hp))
  have hi' := mem_positiveSupport.mp hi
  have hm : ∀ k, p k ≤ p i := by
    intro k
    rcases (hp.1 k).eq_or_lt with e|e
    · exact e.ge.trans hi'.le
    exact hmax k (mem_positiveSupport.mpr e)
  obtain ⟨hl,hu⟩ := bandtest18_max hp ha he hi' hm
  let s := Finset.univ.erase i
  have hc : s.card = n-1 := by simp [s]
  obtain ⟨j,hj,ho⟩ := Finset.exists_max_image s p (Finset.card_pos.mp (by omega))
  have hr : ∀ k, k ≠ i → p k ≤ p j := fun k hk => ho k
    (Finset.mem_erase.mpr ⟨hk,Finset.mem_univ _⟩)
  have hs : ∑ k ∈ s, p k = 1-p i := by
    rw [eq_sub_iff_add_eq,← hp.2]
    exact Finset.sum_erase_add _ _ (Finset.mem_univ _)
  have hb : p j ≤ 1-p i :=
    (Finset.single_le_sum (f := p) (fun k _ => hp.1 k) hj).trans_eq hs
  have ht : 1-p i ≤ (↑(n-1 : ℕ):ℝ)*p j := by
    have h1 := Finset.sum_le_sum ho
    rw [hs,Finset.sum_const,nsmul_eq_mul,hc] at h1
    exact h1
  have hd := bandtest18_deficit ha hh.1
  have hpos : 0 < p j := pos_of_mul_pos_right
    (show 0 < (↑(n-1 : ℕ):ℝ)*p j by linarith only [hu,ht,hd]) (by positivity)
  have hk := bandtest18_kl hh.1 hpos hl hb
  have hlt := (bandtest18_pos hh).trans_le hk
  have hji := (one_lt_div hpos).mp ((log_pos_iff (div_pos hi' hpos).le).mp hlt)
  exact ⟨i,j,hpos,hji,hr,hk,bandtest18_ku ha hh.1 hpos hi' hu ht⟩

end Selection
