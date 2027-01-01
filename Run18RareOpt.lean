import Run18RareCompare
import Run18RareTest
import Run18FloorAll

/-! Compare any global minimum with a full row in the ambient dimension. -/
noncomputable section
open Real
namespace Selection
variable {n : ℕ} [NeZero n] {b h D : ℝ} {p : Fin n → ℝ}

theorem rare18_support (s : Rare18Level b h) (hp : Orbit11Opt false (1+b) h p) :
    1 < (positiveSupport p).card ∧ (positiveSupport p).card ≤ n := by
  have ha : 1 < 1+b := by linarith only [s.order.1]
  have hl := s.level.1.trans_le (hp.2.1.symm.trans_le (entropy_le_log_support hp.1 ha))
  exact ⟨by exact_mod_cast (log_pos_iff (Nat.cast_nonneg _)).mp hl,
    by simpa using (positiveSupport p).card_le_univ⟩

theorem rare18_opt (s : Rare18Level b h) (hp : Orbit11Opt false (1+b) h p)
    (hD : rare18T b h = D) (hd : 0 < D)
    (hu : D+rare18Error b ≤ floor18U (n-1) b) :
    let u := floor18S p b
    √u + √D - 8*√b ≤ rare18C b D (floor18U (n-1) b) *
      (floor18A (D+u)+rare18Error b/2 + b) := by
  have hb := s.order.1
  have ha : 1 < 1+b := by linarith only [hb]
  obtain ⟨hr,hk⟩ := rare18_support s hp
  have hn := hr.trans_le hk
  have hc := rare18_c_pos (u := floor18U (n-1) b) hb hd
    (mul_nonneg (by positivity) (log_nonneg (by exact_mod_cast (show 1 ≤ n-1 by omega))))
  obtain ⟨t,i,c,ht,he⟩ := floor18_candidate hn ha s.level.1
    (hp.2.1.symm.trans_le (entropy_le_log hp.1 ha))
  obtain ⟨j,v,hv⟩ := rare18_box s hn he ht
  have hh := (mul_le_mul_of_nonneg_left
    (isMinOn_iff.mp hp.2.2 t ⟨ht.law,he⟩) (sqrt_nonneg b)).trans (hv.test hD hd hu)
  letI : NeZero (positiveSupport p).card := ⟨by omega⟩
  obtain ⟨q,hs,hq,hf⟩ := floor18_delete (r := (positiveSupport p).card) ha hp rfl
  obtain ⟨k,w,hw,hl⟩ := floor18_row hr ha hq hf
  obtain ⟨l,y,hy⟩ := rare18_box s hr hq.2.1 (show Floor18Atom q k w from ⟨hq.1,hf,hw,hl⟩)
  rw [hs.width_eq hp.1 hq.1] at hh
  exact hy.lower hD hd hc.le hh

end Selection
