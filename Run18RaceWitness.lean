import Run18RaceFit

noncomputable section
open Real Set
namespace Selection

variable {b h : ℝ} {n : ℕ} [NeZero n] {p : Fin n → ℝ}

def Race18Data (b h u z : ℝ) := ∃ y, Race18Fit b h u z y

theorem race18_fit (s : Rare18Level b h) (hp : Orbit11Opt false (1+b) h p) :
    Race18Data b h (floor18S p b) (race18Z b h (gaussianWidth p)) := by
  have ha : 1 < 1+b := by linarith only [s.order.1]
  have hr := (rare18_support s hp).1
  letI : NeZero (positiveSupport p).card := ⟨by omega⟩
  obtain ⟨q,hs,hq,hf⟩ := floor18_delete (r := (positiveSupport p).card) ha hp rfl
  obtain ⟨k,w,hw,hl⟩ := floor18_row hr ha hq hf
  obtain ⟨l,y,hy⟩ := rare18_box s hr hq.2.1 (show Floor18Atom q k w from ⟨hq.1,hf,hw,hl⟩)
  rw [hs.width_eq hp.1 hq.1]
  exact ⟨_,hy.fit⟩

theorem race18_trial (s : Rare18Level b h) (hp : Orbit11Opt false (1+b) h p)
    {r : ℕ} (hr : 1 < r) (hn : r ≤ n) :
    ∃ z : ℝ, race18Z b h (gaussianWidth p) ≤ z ∧ Race18Data b h (floor18U (r-1) b) z := by
  have ha : 1 < 1+b := by linarith only [s.order.1]
  letI : NeZero r := ⟨by omega⟩
  have hh : h ≤ log r := s.level.2.le.trans
    (log_le_log (by norm_num) (by exact_mod_cast (show 2 ≤ r by omega)))
  obtain ⟨q,i,c,hq,he⟩ := floor18_candidate hr ha s.level.1 hh
  obtain ⟨j,w,hw⟩ := rare18_box s hr he hq
  have ht := floor18_compete ha hp hn hq.law he
  exact ⟨race18Z b h (gaussianWidth q),div_le_div_of_nonneg_right (mul_le_mul_of_nonneg_left ht (sqrt_nonneg b))
    (rare18_charge s.order.1 s.level.1).1.le,_,hw.fit⟩

end Selection
