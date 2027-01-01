import Run18FloorHead

noncomputable section
open Real
namespace Selection

theorem Floor18Case.mass {n : ℕ} [NeZero n] {p : Fin n → ℝ} {b h : ℝ}
    (s : Floor18Case b h p) :
    0 ≤ floor18A (floor18T b h) - (1-topValue p)*floor18A (floor18S p b) ∧
    floor18A (floor18T b h) - (1-topValue p)*floor18A (floor18S p b) ≤
      b*log 2 + 2*b/floor18S p b := by
  have hr := s.dimension.2.1
  have hm : 1 < (positiveSupport p).card := by omega
  letI : NeZero (positiveSupport p).card := ⟨by omega⟩
  have ha : 1 < 1+b := by linarith only [s.pos]
  obtain ⟨q,hs,hq,hf⟩ := floor18_delete ha s.opt rfl
  obtain ⟨i,c,hc,hi⟩ := floor18_row hm ha hq hf
  have ht : Floor18Atom q i c := ⟨hq.1,hf,hc,hi⟩
  have hv := floor18_power (show 0 < (positiveSupport p).card-1 by omega) s.pos
    (ht.mass hm).1 (ht.power hm ha hq.2.1)
  have hh := ht.head hm s.opt.1 hs
  have hd : topValue p - q i ≤ 2*b/floor18S p b :=
    (show topValue p - q i ≤ 1/(↑((positiveSupport p).card-1 : ℕ) : ℝ) by linarith only [hh.2]).trans (floor18_recip (by omega) s.pos)
  have hs' := sub_nonneg.mpr hh.1
  have ha' := (floor18_a_pos s.location.1).le
  have he := mul_le_of_le_one_right hs' (floor18_a_one (floor18S p b)).le
  change 0 ≤ floor18A (floor18T b h) - (1-q i)*floor18A (floor18S p b) ∧
    floor18A (floor18T b h) - (1-q i)*floor18A (floor18S p b) ≤ b*log 2 at hv
  constructor
  · linarith only [hv.1,mul_nonneg hs' ha']
  linarith only [hv.2,hd,he]

end Selection
