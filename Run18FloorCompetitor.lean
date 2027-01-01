import Run18FloorRows
import Run18FloorAtom
import NearAnchor

/-! For every feasible support there is a full row on that support,
including the right endpoint of the entropy interval. -/
noncomputable section
open Real Set
namespace Selection

variable {r n : ℕ} {a h : ℝ}

theorem floor18_candidate (hr : 1 < r) (ha : 1 < a) (hh : 0 < h) (hl : h ≤ log r) :
    ∃ (q : Fin r → ℝ) (i : Fin r) (c : ℝ), Floor18Atom q i c ∧ entropy a q = h := by
  have hr' : 0 < r := by omega
  rcases lt_or_eq_of_le hl with hlt|hEq
  · obtain ⟨q,hq,_⟩ := list12_q_unique ha hr le_rfl hh hlt
    have hf := support_all_iff.mpr (hq.support hr)
    obtain ⟨x,y,ht⟩ := hq.2
    obtain ⟨i,hi⟩ := floor18_one ht.2.2.2.1 hr
    exact ⟨q,i,y,⟨hq.1.1,hf,ht.1,hi⟩,hq.1.2.1⟩
  have hu := nearUniform_law hr'
  refine ⟨nearUniform r,⟨0,hr'⟩,(r:ℝ)⁻¹,
    ⟨hu,nearUniform_pos hr',inv_pos.mpr (Nat.cast_pos.mpr hr'),fun _ _ => by simp [nearUniform,one_div]⟩,?_⟩
  rw [hEq]
  exact (entropy_eq_log_iff hu ha).mpr fun _ => by simp [nearUniform,one_div]

theorem floor18_compete [NeZero n] [NeZero r] (ha : 1 < a)
    {p : Fin n → ℝ} (hp : Orbit11Opt false a h p)
    (hr : r ≤ n) {q : Fin r → ℝ} (hq : Law q) (he : entropy a q = h) :
    gaussianWidth p ≤ gaussianWidth q := by
  obtain ⟨z,hz,hs⟩ := rank_copy hq (show (positiveSupport q).card ≤ n from
    (show (positiveSupport q).card ≤ r by simpa using (positiveSupport q).card_le_univ).trans hr)
  have hm : IsMinOn gaussianWidth {v | Law v ∧ entropy a v = h} p := hp.2.2
  exact (isMinOn_iff.mp hm z ⟨hz,(hs.entropy_eq hq hz ha).symm.trans he⟩).trans_eq
    (hs.width_eq hq hz).symm

end Selection
