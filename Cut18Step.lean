import Cut18Global
import Orbit12Turn

/-! Reduction to adjacent insertions. A single fixed insertion witnesses
distinct minimizing supports at every order up to the global cutoff. -/
noncomputable section
open Real Set
namespace Selection

theorem cut18_step {k : ℕ} {w : ℝ} (hk : 2 ≤ k)
    (hw : w ∈ Icc 0 (orbit11UniformWidth k)) (n : ℕ) : ∀ [NeZero n], k < n →
    ∃ j, k ≤ j ∧ j < n ∧ w ≤ orbit11UniformWidth j ∧
      orbit12Cut n k w = orbit12Cut (j+1) j w := by
  induction n with
  | zero => intro _ hn; omega
  | succ m ih =>
    intro _ hn
    rcases eq_or_lt_of_le (Nat.le_of_lt_succ hn) with e|e
    · subst m
      exact ⟨k,le_rfl,Nat.lt_succ_self _,hw.2,rfl⟩
    letI : NeZero m := ⟨by omega⟩
    have hp : 0 < k := by omega
    rw [orbit12_update hp e.le (Nat.le_succ m) hw]
    rcases le_total (orbit12Cut m k w) (orbit12Cut (m+1) m w) with h|h
    · exact ⟨m,e.le,Nat.lt_succ_self _,hw.2.trans (orbit12_uniform_lt hp e).le,
        max_eq_right h⟩
    obtain ⟨j,hk',hj,hw',ht⟩ := ih e
    exact ⟨j,hk',hj.trans (Nat.lt_succ_self _),hw',(max_eq_left h).trans ht⟩

theorem cut18_adjacent :
    ∃ j, 2 ≤ j ∧ ∃ z ∈ Icc 0 (orbit11UniformWidth j),
      Cut18Bounds (orbit12Cut (j+1) j z) ∧ orbit12Cut (j+1) j z < triadOrder := by
  obtain ⟨d,inst,k,hk,hkd,z,hz,hb,hu⟩ := cut18_attained
  obtain ⟨j,hj,_,hw,he⟩ := cut18_step hk hz d hkd
  rw [he] at hb hu
  exact ⟨j,hk.trans hj,z,⟨hz.1,hw⟩,hb,hu⟩

def Cut18Tie (j : ℕ) (α : ℝ) :=
  ∃ h ∈ Ioc 0 (log j), List12Win (j+1) α h (j+1) ∧
    ∃ i ≤ j, List12Win (j+1) α h i

variable {j : ℕ} {z α w : ℝ}

theorem cut18_at_tie (hj : 2 ≤ j) (ha : 1 < α)
    (hw : w ∈ Icc 0 (orbit11UniformWidth j))
    (he : orbit12Cut (j+1) j w = α) : Cut18Tie j α := by
  have hp : 0 < j := by omega
  letI : NeZero j := ⟨hp.ne'⟩
  obtain ⟨p,hp',hsize⟩ := (orbit12_cut_big hp (Nat.le_succ j) hw ha).mpr he.ge
  obtain ⟨q,hq',hs⟩ := (orbit12_cut_small hp (Nat.le_succ j) hw ha).mpr he.le
  change j < (positiveSupport p).card at hsize
  change (positiveSupport q).card ≤ j at hs
  have hle : (positiveSupport p).card ≤ j+1 := by
    simpa using (positiveSupport p).card_le_univ
  have hw' := orbit12_width_bound hp (Nat.le_succ j) hw
  let h := orbit12Inverse false (j+1) α w
  have hzero : 0 < h := by
    have h0 := (orbit12_right false ha hw').1.1
    refine lt_of_le_of_ne h0 (fun h' => ?_)
    have heq := ((orbit12_fixed ha hw').mp hp').2.1.trans h'.symm
    have := (entropy_eq_zero_iff hp'.1 ha).mp heq
    omega
  have hh : h ≤ log j := by
    unfold h
    rw [←(orbit12_low_eq ha (Nat.le_succ j) hw).mpr ⟨q,hq',hs⟩]
    exact (orbit12_right false ha (orbit12_low_top j hw)).1.2
  exact ⟨h,⟨hzero,hh⟩,(orbit12_max_entropy_sizes ha hw').mp ⟨p,hp',by omega⟩,
    _,hs,(orbit12_max_entropy_sizes ha hw').mp ⟨q,hq',rfl⟩⟩

theorem cut18_ties_below (hj : 2 ≤ j) (hz : z ∈ Icc 0 (orbit11UniformWidth j))
    (ha : 1 < α) (hc : α ≤ orbit12Cut (j+1) j z) : Cut18Tie j α := by
  have hp : 0 < j := by omega
  have hu := orbit12_cut_continuous hp (Nat.le_succ j)
  have hsub : Icc (0:ℝ) z ⊆ Icc 0 (orbit11UniformWidth j) := Icc_subset_Icc_right hz.2
  have he := orbit12_cut_zero hp (Nat.le_succ j)
  obtain ⟨w,hw,h⟩ := intermediate_value_Icc hz.1 (hu.mono hsub)
    (show α ∈ Icc _ _ from ⟨he.trans_le ha.le,hc⟩)
  exact cut18_at_tie hj ha (hsub hw) h

end Selection
