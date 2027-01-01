import Run18GiniFit

noncomputable section
open Real Set
namespace Selection

variable {b h : ℝ} {n : ℕ} [NeZero n] {p : Fin n → ℝ}

def Gini18Data (b h u z : ℝ) := ∃ y, Gini18Fit b h u z y

theorem gini18_support (s : Gini18Level b h) (hp : Orbit11Opt false (1+b) h p) :
    1 < (positiveSupport p).card ∧ (positiveSupport p).card ≤ n := by
  have ha : 1 < 1+b := by linarith only [s.order.1]
  have hl := s.level.trans_le (hp.2.1.symm.trans_le (entropy_le_log_support hp.1 ha))
  exact ⟨by exact_mod_cast (log_pos_iff (Nat.cast_nonneg _)).mp hl,
    by simpa using (positiveSupport p).card_le_univ⟩

theorem gini18_fit (s : Gini18Level b h) (hp : Orbit11Opt false (1+b) h p) :
    Gini18Data b h (floor18S p b) (race18Z b h (gaussianWidth p)) := by
  have ha : 1 < 1+b := by linarith only [s.order.1]
  have hr := (gini18_support s hp).1
  letI : NeZero (positiveSupport p).card := ⟨by omega⟩
  obtain ⟨q,hs,hq,hf⟩ := floor18_delete (r := (positiveSupport p).card) ha hp rfl
  obtain ⟨k,w,hw,hl⟩ := floor18_row hr ha hq hf
  obtain ⟨l,y,hy,hc⟩ := gini18_orient (show Floor18Atom q k w from ⟨hq.1,hf,hw,hl⟩) hr
  rw [hs.width_eq hp.1 hq.1]
  exact ⟨_,hy.gini18_fit hr hc s hq.2.1⟩

theorem gini18_trial (s : Gini18Level b h) (hp : Orbit11Opt false (1+b) h p)
    {r : ℕ} (hr : 1 < r) (hn : r ≤ n) (hh : h ≤ log r) :
    ∃ z : ℝ, race18Z b h (gaussianWidth p) ≤ z ∧ Gini18Data b h (floor18U (r-1) b) z := by
  have ha : 1 < 1+b := by linarith only [s.order.1]
  letI : NeZero r := ⟨by omega⟩
  obtain ⟨q,i,c,hq,he⟩ := floor18_candidate hr ha s.level hh
  obtain ⟨j,w,hw,hc⟩ := gini18_orient hq hr
  have ht := floor18_compete ha hp hn hq.law he
  exact ⟨race18Z b h (gaussianWidth q),div_le_div_of_nonneg_right (mul_le_mul_of_nonneg_left ht (sqrt_nonneg b))
    (rare18_charge s.order.1 s.level).1.le,_,hw.gini18_fit hr hc s he⟩

end Selection
