import Full18Count
import Orbit11Pattern

/-! The one-small orbit is the only possible maximum when every atom
of that optimizer lies inside the curvature window. -/
noncomputable section
open Real Set
namespace Selection
variable {n : ℕ} [NeZero n] {p c : Fin n → ℝ} {α h D : ℝ} {i j : Fin n}

theorem Full18Window.max_single (hw : Full18Window p α D) (hs : PriceSolution α h p c)
    (hm : IsLocalMaxOn gaussianWidth
      {q | Law q ∧ entropy α q = h ∧ positiveSupport q = positiveSupport p} p)
    (hij : p i < p j) : ¬MassRepeated p (p i) := by
  rintro ⟨a,b,hab,ha,hb⟩
  obtain ⟨T,η,hf⟩ := hs.affine hw.order
  have hi := hw.full a
  have hj := ha.trans_lt hij
  have hl := (hw.signs hs hf hj).1
  rw [hs.near_ratio_eq hf hi] at hl
  exact hl.not_le (gaussian_max_exchange hs hw.order hi hf hab (ha.trans hb.symm) hj hm)

theorem Full18Window.max_shape (hw : Full18Window p α D) (hp : Law p) (he : entropy α p = h)
    (hm : IsMaxOn gaussianWidth {q | Law q ∧ entropy α q = h} p) :
    (positiveMasses p).card ≤ 2 ∧ ∀ i j, p i < p j → ¬MassRepeated p (p i) := by
  by_cases hh : h = 0 ∨ h = log n
  · have hu := near_entropy_endpoint hw.order hp he hh
    refine ⟨hu.trans (by decide),?_⟩
    intro i j hij _
    exact hij.ne (Finset.card_le_one.mp hu _
      (mem_positiveMasses.mpr ⟨i,hw.full i,rfl⟩) _
      (mem_positiveMasses.mpr ⟨j,hw.full j,rfl⟩))
  push_neg at hh
  have ht := ((entropy_nonneg hp hw.order).trans_eq he).lt_of_ne hh.1.symm
  have hu := (he.symm.trans_le (entropy_le_log hp hw.order)).lt_of_ne hh.2
  obtain ⟨c,hs,_⟩ := max_solution hw.order ht hu hp he hm
  have hl : IsLocalMaxOn gaussianWidth
      {q | Law q ∧ entropy α q = h ∧ positiveSupport q = positiveSupport p} p := by
    filter_upwards [self_mem_nhdsWithin] with q hq
    exact isMaxOn_iff.mp hm q ⟨hq.1,hq.2.1⟩
  exact ⟨hw.two hs,fun _ _ h => hw.max_single hs hl h⟩

theorem Full18Window.max_orbit (hw : Full18Window p α D)
    (ho : Orbit11Opt true α h p) (hu : h < log n) :
    Orbit11Pattern p (n-1) 0 1 := by
  have hm := hw.max_shape ho.1 ho.2.1 ho.2.2
  obtain ⟨k,l,hk,hl,hn,he,x,z,ht⟩ := near_orbit_pattern false hw.order ho.1 hw.full
    hm.1 (ho.2.1.trans_lt hu).ne hm.2
  change l = 1 at he
  have hp : Orbit11Pattern p k 0 l := Or.inr ⟨_,_,_,orbit11_two hk hl ht⟩
  rwa [he,show k = n-1 by omega] at hp

end Selection
