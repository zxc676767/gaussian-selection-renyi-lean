import Tail18Band

/-! Exact strict deletion bound, with Jensen on both blocks. -/
noncomputable section
open Real Set
namespace Selection

variable {n j l : ℕ} {p : Fin n → ℝ} {a d h : ℝ}

theorem tail18_deletion (hp : Law p) (ha : 1 < a)
    (hj : 0 < j) (hl : 0 < l) (hn : j + l = n)
    (hd : 0 < d) (hsmall : (n:ℝ)*d < 1)
    (s : Finset (Fin n)) (hc : s.card = l) (hs : ∀ i ∈ s, p i < d) :
    entropy a p < tail18Level j l a d := by
  have hc' : (sᶜ : Finset (Fin n)).card = j := by
    rw [Finset.card_compl,Fintype.card_fin,hc]; omega
  let x := ∑ i ∈ sᶜ, p i
  have eq : (∑ i ∈ s, p i) = 1-x := by
    rw [eq_sub_iff_add_eq]
    exact (Finset.sum_add_sum_compl s p).trans hp.2
  have hx : x ≤ 1 := by
    have hnn := Finset.sum_nonneg (s := s) (fun i _ => hp.1 i)
    rwa [eq,sub_nonneg] at hnn
  have hlt : 1-(l:ℝ)*d < x := by
    have hs' := Finset.sum_lt_sum_of_nonempty
      (show s.Nonempty from Finset.card_pos.mp (hc.symm ▸ hl)) hs
    rw [eq,Finset.sum_const,nsmul_eq_mul,hc] at hs'
    linarith only [hs']
  have hr := tail18_match hj hl ha hd (by rw [← Nat.cast_add,hn];exact hsmall)
  have hm := twoPower_strict hj hl ha (Ioo_subset_Icc_self hr.1)
    ⟨(hr.1.1.trans hlt).le,hx⟩ hlt
  have hj' := tail18_block hp ha sᶜ hc' hj
  have hl' := tail18_block hp ha s hc hl
  rw [eq] at hl'
  have hb : twoPower j l a x ≤ ∑ i, p i ^ a := by
    refine (add_le_add hj' hl').trans_eq ?_
    rw [add_comm,Finset.sum_add_sum_compl]
  have ht := hm.trans_le hb
  rw [hr.2,(entropy_fiber_eq_power hp ha _).mp rfl,exp_lt_exp] at ht
  by_contra! hle
  exact ht.not_le (mul_le_mul_of_nonpos_left hle (sub_neg.mpr ha).le)

theorem tail18_count (hp : Law p) (ha : 1 < a)
    (hj : 0 < j) (hl : 0 < l) (hn : j + l = n)
    (hd : 0 < d) (hsmall : (n:ℝ)*d < 1)
    (hh : tail18Level j l a d ≤ entropy a p) :
    (Finset.univ.filter (fun i => p i < d)).card < l := by
  by_contra! hle
  obtain ⟨s,hs,hc⟩ := Finset.exists_subset_card_eq hle
  exact hh.not_lt (tail18_deletion hp ha hj hl hn hd hsmall s hc
    (fun i hi => (Finset.mem_filter.mp (hs hi)).2))

end Selection

