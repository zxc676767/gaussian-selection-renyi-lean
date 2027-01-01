import Run18FloorCompetitor
import Run18FloorBand

/-! The two comparisons use the actual minimizing support for the lower
bound and *any* feasible support for the upper bound. -/
noncomputable section
open Real Set
namespace Selection

variable {n r : ℕ} [NeZero n] {p : Fin n → ℝ} {b h : ℝ}

def floor18S (p : Fin n → ℝ) (b : ℝ) := floor18U ((positiveSupport p).card-1) b

theorem floor18_lower (hb : 0 < b) (hp : Orbit11Opt false (1+b) h p)
    (hr : 2 < (positiveSupport p).card) :
    (floor18A (floor18T b h)-b*log 2)*floor18F (floor18S p b) - 5*√b ≤
      √b * gaussianWidth p := by
  have ha : 1 < 1+b := by linarith only [hb]
  letI : NeZero (positiveSupport p).card := ⟨by omega⟩
  obtain ⟨q,hs,hq,hf⟩ := floor18_delete ha hp rfl
  obtain ⟨i,c,hc,hi⟩ := floor18_row (by omega) ha hq hf
  have hh : Floor18Atom q i c := ⟨hq.1,hf,hc,hi⟩
  rw [hs.width_eq hp.1 hq.1]
  exact (hh.band hr hb hq.2.1).1

theorem floor18_upper (hb : 0 < b) (hp : Orbit11Opt false (1+b) h p)
    (hr : 2 < r) (hn : r ≤ n) (hh : 0 < h) (hl : h ≤ log r) :
    √b * gaussianWidth p ≤
      floor18A (floor18T b h)*floor18F (floor18U (r-1) b) + 5*√b := by
  have ha : 1 < 1+b := by linarith only [hb]
  letI : NeZero r := ⟨by omega⟩
  obtain ⟨q,i,c,hq,he⟩ := floor18_candidate (by omega : 1 < r) ha hh hl
  exact (mul_le_mul_of_nonneg_left (floor18_compete ha hp hn hq.law he)
    (sqrt_nonneg _)).trans (hq.band hr hb he).2

theorem floor18_test (hb : 0 < b) (hp : Orbit11Opt false (1+b) h p)
    (hh : log 2 < h) (hn : r ≤ n) (hl : h ≤ log r) :
    (floor18A (floor18T b h)-b*log 2)*floor18F (floor18S p b) ≤
      floor18A (floor18T b h)*floor18F (floor18U (r-1) b) + 10*√b := by
  have ha : 1 < 1+b := by linarith only [hb]
  have he : h ≤ log (positiveSupport p).card :=
    hp.2.1.symm.trans_le (entropy_le_log_support hp.1 ha)
  have h0' := (log_pos (show (1:ℝ) < 2 by norm_num)).trans hh
  have ht {k : ℕ} (hx : h ≤ log k) : 2 < k := by
    have hv := (log_pos_iff (Nat.cast_nonneg k)).mp (h0'.trans_le hx)
    have hu : (2:ℝ) < k := (log_lt_log_iff (by norm_num)
      (zero_lt_one.trans hv)).mp (hh.trans_le hx)
    exact_mod_cast hu
  linarith only [floor18_lower hb hp (ht he),floor18_upper hb hp (ht hl) hn h0' hl]

end Selection
