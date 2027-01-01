import Orbit12Rule

/-! At fixed width, the distinct-support tie orders have an explicit
list of at most n - 2 entries. This says nothing about ties of laws
of the same size. -/
noncomputable section
open Real Set
namespace Selection

variable {n : ℕ} [NeZero n] {w α : ℝ}

def orbit12Ties (n : ℕ) [NeZero n] (w : ℝ) :=
  ((Finset.Ico 2 n).filter (fun k =>
    w ≤ orbit11UniformWidth k ∧ 1 < orbit12Cut n k w)).image (fun k => orbit12Cut n k w)

theorem orbit12_ties_count (n : ℕ) [NeZero n] (w : ℝ) :
    (orbit12Ties n w).card ≤ n-2 := by
  unfold orbit12Ties
  exact Finset.card_image_le.trans ((Finset.card_filter_le _ _).trans
    (by rw [Nat.card_Ico]))

theorem orbit12_ties_iff (hw : 0 ≤ w) :
    α ∈ orbit12Ties n w ↔
      1 < α ∧ ∃ j k, Orbit12Size n α w j ∧ Orbit12Size n α w k ∧ j < k := by
  simp only [orbit12Ties,Finset.mem_image,Finset.mem_filter,Finset.mem_Ico]
  constructor
  · rintro ⟨k,⟨⟨hk,hn⟩,hk',ha⟩,rfl⟩
    have h : 0 < k := by omega
    obtain ⟨p,hp,hp'⟩ := (orbit12_cut_small h hn.le ⟨hw,hk'⟩ ha).mpr le_rfl
    obtain ⟨q,hq,hq'⟩ := (orbit12_cut_big h hn.le ⟨hw,hk'⟩ ha).mpr le_rfl
    exact ⟨ha,_,_,⟨p,hp,rfl⟩,⟨q,hq,rfl⟩,(show (positiveSupport p).card ≤ k from hp').trans_lt hq'⟩
  rintro ⟨ha,j,k,⟨p,hp,hj⟩,⟨q,hq,hk⟩,hjk⟩
  have hj' := (support_pos hp.1).trans_eq hj
  have hk' : k ≤ n := hk.ge.trans (by simpa using (positiveSupport q).card_le_univ)
  have hn := hjk.trans_le hk'
  have hw' : w ∈ Icc 0 (orbit11UniformWidth j) :=
    ⟨hw,hp.2.1.ge.trans (orbit12_reach hj' hp.1 hj.le)⟩
  have he : orbit12Cut n j w = α := le_antisymm
    ((orbit12_cut_small hj' hn.le hw' ha).mp ⟨p,hp,hj.le⟩)
    ((orbit12_cut_big hj' hn.le hw' ha).mp ⟨q,hq,hjk.trans_eq hk.symm⟩)
  have hj2 : 2 ≤ j := by
    by_contra! h
    have h1 : j = 1 := by omega
    have h0 : w = 0 := hp.2.1.symm.trans (orbit12_vertex hp.1 (hj.trans h1))
    rw [h0,orbit12_cut_zero hj' hn.le] at he
    exact ha.ne he
  exact ⟨j,⟨⟨hj2,hn⟩,hw'.2,ha.trans_eq he.symm⟩,he⟩

end Selection
