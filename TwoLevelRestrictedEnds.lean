import TwoLevelRestricted

/-! The P family includes the uniform endpoint at every integral exp h.
The support size and both multiplicities can be read off from h alone. -/
noncomputable section
namespace Selection
variable {n k l : ℕ} {p : Fin n → ℝ} {α h : ℝ}

def smallEnd (p : Fin n → ℝ) : Prop :=
  ∃ k l : ℕ, 0 < k ∧ l ≤ 1 ∧ TwoPattern p k l

def endSupport (h : ℝ) : ℕ := ⌈Real.exp h⌉₊

def endUpper (h : ℝ) : ℕ :=
  if h = Real.log (endSupport h) then endSupport h else endSupport h - 1

theorem endSupport_pos (h : ℝ) : 0 < endSupport h :=
  Nat.ceil_pos.mpr (Real.exp_pos h)

theorem endIndex (hn : 0 < n) (h0 : 0 ≤ h) (hh : h ≤ Real.log n) :
    twoIndex n h (endUpper h,endSupport h) := by
  have hr := endSupport_pos h
  have hu : endSupport h ≤ n :=
    Nat.ceil_le.mpr ((Real.le_log_iff_exp_le (Nat.cast_pos.mpr hn)).mp hh)
  have hle : h ≤ Real.log (endSupport h) :=
    (Real.le_log_iff_exp_le (Nat.cast_pos.mpr hr)).mpr (Nat.le_ceil _)
  unfold endUpper
  split
  next he => exact ⟨hr,le_rfl,hu,.inl ⟨rfl,he⟩⟩
  next he =>
    have hl := lt_of_le_of_ne hle he
    have hk : 0 < endSupport h - 1 := by
      by_contra! h'
      have hr' : endSupport h = 1 := by omega
      rw [hr', Nat.cast_one, Real.log_one] at hl
      exact (not_le.mpr hl) h0
    have hk' : endSupport h - 1 < ⌈Real.exp h⌉₊ := by
      change endSupport h - 1 < endSupport h
      omega
    exact ⟨hk,Nat.sub_le _ _,hu,.inr ⟨(Real.log_lt_iff_lt_exp
      (Nat.cast_pos.mpr hk)).mpr (Nat.lt_ceil.mp hk'),hl⟩⟩


theorem endIndex_forced (hα : 1 < α) (hp : Law p) (he : entropy α p = h)
    (hk : 0 < k) (hl : l ≤ 1) (ht : TwoPattern p k l) :
    endSupport h = k+l ∧ endUpper h = k := by
  have hi := twoIndex_of_pattern hα hp he ht hk
  rcases hi.2.2.2 with ⟨hkr,hlog⟩|⟨lo,hu⟩
  · change k = k+l at hkr
    change h = Real.log k at hlog
    have hr : endSupport h = k := by
      rw [endSupport,hlog,Real.exp_log (Nat.cast_pos.mpr hk),Nat.ceil_natCast]
    refine ⟨hr.trans hkr,?_⟩
    rw [endUpper,hr,if_pos hlog]
  · change Real.log k < h at lo
    change h < Real.log (↑(k+l) : ℝ) at hu
    have hk' := Nat.lt_ceil.mpr ((Real.log_lt_iff_lt_exp (Nat.cast_pos.mpr hk)).mp lo)
    have hr' := Nat.ceil_le.mpr ((Real.le_log_iff_exp_le
      (Nat.cast_pos.mpr (show 0 < k+l by omega))).mp hu.le)
    have hr : endSupport h = k+l := by unfold endSupport; omega
    refine ⟨hr,?_⟩
    rw [endUpper,hr,if_neg hu.ne]
    omega

theorem smallEnd_iff (hα : 1 < α) (hp : Law p) (he : entropy α p = h) :
    smallEnd p ↔ TwoPattern p (endUpper h) (endSupport h - endUpper h) := by
  constructor
  · rintro ⟨k,l,hk,hl,ht⟩
    obtain ⟨hr,hk'⟩ := endIndex_forced hα hp he hk hl ht
    rw [hr,hk',Nat.add_sub_cancel_left]
    exact ht
  intro ht
  have hn : 0 < n := by
    have he' : (positiveSupport p).card ≤ n := by simpa using (positiveSupport p).card_le_univ
    exact (support_pos hp).trans_le he'
  have hi := endIndex hn ((entropy_nonneg hp hα).trans_eq he)
    (he.symm.trans_le (entropy_le_log hp hα))
  exact ⟨_,_,hi.1,by unfold endUpper; split <;> omega,ht⟩

theorem smallEnd_support (hα : 1 < α) (hp : Law p) (he : entropy α p = h)
    (ht : smallEnd p) : (positiveSupport p).card = ⌈Real.exp h⌉₊ := by
  obtain ⟨k,l,hk,hl,hs⟩ := ht
  exact hs.support_card.trans (endIndex_forced hα hp he hk hl hs).1.symm

/-- The P representative with a single smaller positive mass, or uniform
if exp h is an integer. -/
theorem unique_P (hn : 0 < n) (hα : 1 < α) (hh : h ∈ Set.Icc 0 (Real.log n)) :
    ∃! p : Fin n → ℝ, Law p ∧ entropy α p = h ∧ smallEnd p ∧ Antitone p := by
  have hi := endIndex hn hh.1 hh.2
  obtain ⟨p,⟨hp,ht⟩,hu⟩ := twoIndex_realized hα hi
  refine ⟨p,⟨hp.1,hp.2.1,(smallEnd_iff hα hp.1 hp.2.1).mpr ht,hp.2.2.2⟩,?_⟩
  rintro q ⟨hq,he,hs,hq'⟩
  have hm := (smallEnd_iff hα hq he).mp hs
  exact pattern_sorted_unique hi.1 hα hq he hm hq' hp.1 hp.2.1 ht hp.2.2.2

end Selection
