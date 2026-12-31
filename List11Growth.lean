import List11Reduce
import TwoLevelRestricted

noncomputable section
open Set Real MeasureTheory ProbabilityTheory Filter
open scoped Topology
namespace Selection

variable {n : ℕ} [NeZero n] {α h : ℝ} {p q : Fin (n+1) → ℝ}

theorem list11_new_row (hn : 3 ≤ n) (ha : 1 < α) (hh : 0 < h) (hu : h ≤ log n)
    (hd : List11Dichotomy (n+1) α h) (hq : q ∈ fullList (n+1) α h)
    (hQ : TwoPattern q 1 n) (ho : Orbit11Opt false α h p)
    (hc : (positiveSupport p).card = n+1) :
    ∃ σ : Equiv.Perm (Fin (n+1)), p = q ∘ σ := by
  have h2 := (hd p ho).resolve_right (by omega)
  obtain ⟨r,hr,σ,rfl⟩ := list11_sorted ha ho h2
  rw [orbit11_support_perm] at hc
  have hs : positiveSupport r = Finset.univ := Finset.eq_univ_of_card _
    (hc.trans (Fintype.card_fin _).symm)
  have hrf : r ∈ fullList (n+1) α h := ⟨hr.1,fun i =>
    mem_positiveSupport.mp (by rw [hs];exact Finset.mem_univ i)⟩
  have he := Nat.ceil_le.mpr ((le_log_iff_exp_le
    (Nat.cast_pos.mpr (NeZero.pos n))).mp hu)
  have hp : TwoPattern r 1 n := by
    rcases hr.2 with (ht|ht)|⟨l,_,_,ht⟩
    · have h := ht.support_card
      omega
    · have h := ht.support_card
      omega
    have h := ht.support_card
    rwa [show l = n by omega] at ht
  have he' : h < log (↑(n+1:ℕ)) := hu.trans_lt
    (log_lt_log (Nat.cast_pos.mpr (NeZero.pos n)) (by exact_mod_cast Nat.lt_succ_self n))
  have hu' := unique_Q (Nat.succ_pos n) ha hh he'
  have hqr := hu'.unique ⟨hrf,by simpa using hp⟩ ⟨hq,by simpa using hQ⟩
  exact ⟨σ,by rw [hqr]⟩

theorem list11_step (hn : 3 ≤ n) (ha : 1 < α) (hh : 0 < h) (hu : h ≤ log n)
    (hd : List11Dichotomy (n+1) α h) (hq : q ∈ fullList (n+1) α h)
    (hQ : TwoPattern q 1 n) :
    orbit11Answer false (n+1) α h =
      min (orbit11Answer false n α h) (gaussianWidth q) := by
  have he := hq.1.2.1
  have hp := hq.1.1
  apply le_antisymm (le_min (orbit11_min_mono ha ⟨hh.le,hu⟩ (Nat.le_succ n))
    (orbit11_min_bound ha hp he))
  obtain ⟨p,ho⟩ := orbit11_min_achieved (n := n+1) ha
    ⟨hh.le,he.symm.trans_le (entropy_le_log hp ha)⟩
  by_cases hc : (positiveSupport p).card = n+1
  · obtain ⟨σ,rfl⟩ := list11_new_row hn ha hh hu hd hq hQ ho hc
    rw [orbit11_min_answer ha ho.1 ho.2.1 ho.2.2,gaussianWidth_perm]
    exact min_le_right _ _
  obtain ⟨k,l,m,S,u,hv,hw,σ,rfl⟩ := (orbit11_opt_iff ha).mp ho
  rw [orbit11_support_perm,S.size ha hv] at hc
  have hk := S.1
  have ht := S.min_transfer ha (by omega : k+l+m ≤ n) (Nat.le_succ n) hv hw
  exact (min_le_left _ _).trans_eq (ht.symm.trans hw)

end Selection
