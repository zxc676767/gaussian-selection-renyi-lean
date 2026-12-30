import NearDenseSigns
import NearOrbit

/-! The two extremal orbits in the explicit high entropy window. -/
noncomputable section
open Real Set
namespace Selection

variable {n : ℕ} [NeZero n] {p q : Fin n → ℝ} {α h D : ℝ}

theorem DenseWindow.min_shape (hw : DenseWindow n α h D) (hp : Law p) (he : entropy α p = h)
    (hm : IsMinOn gaussianWidth {q | Law q ∧ entropy α q = h} p) :
    (positiveMasses p).card ≤ 2 ∧ ∀ i j, p i < p j → ¬MassRepeated p (p j) := by
  obtain ⟨c,hs⟩ := min_solution hw.order hp he hm
  have hl : IsLocalMinOn gaussianWidth
      {q | Law q ∧ entropy α q = h ∧ positiveSupport q = positiveSupport p} p := by
    filter_upwards [self_mem_nhdsWithin] with q hq
    exact isMinOn_iff.mp hm q ⟨hq.1,hq.2.1⟩
  exact ⟨hw.two hs,fun _ _ h => hw.min_single hs hl h⟩

theorem DenseWindow.max_shape (hw : DenseWindow n α h D) (hp : Law p) (he : entropy α p = h)
    (hm : IsMaxOn gaussianWidth {q | Law q ∧ entropy α q = h} p) :
    (positiveMasses p).card ≤ 2 ∧ ∀ i j, p i < p j → ¬MassRepeated p (p i) := by
  by_cases hh : h = 0 ∨ h = log n
  · have hu := near_entropy_endpoint hw.order hp he hh
    refine ⟨hu.trans (by decide),?_⟩
    intro i j hij _
    exact hij.ne (Finset.card_le_one.mp hu _
      (mem_positiveMasses.mpr ⟨i,hw.full hp he i,rfl⟩) _
      (mem_positiveMasses.mpr ⟨j,hw.full hp he j,rfl⟩))
  push_neg at hh
  have ht := ((entropy_nonneg hp hw.order).trans_eq he).lt_of_ne hh.1.symm
  have hu := (he.symm.trans_le (entropy_le_log hp hw.order)).lt_of_ne hh.2
  obtain ⟨c,hs,_⟩ := max_solution hw.order ht hu hp he hm
  have hl : IsLocalMaxOn gaussianWidth
      {q | Law q ∧ entropy α q = h ∧ positiveSupport q = positiveSupport p} p := by
    filter_upwards [self_mem_nhdsWithin] with q hq
    exact isMaxOn_iff.mp hm q ⟨hq.1,hq.2.1⟩
  exact ⟨hw.two hs,fun _ _ h => hw.max_single hs hl h⟩

theorem DenseWindow.min_iff (hw : DenseWindow n α h D) (hp : Law p) (he : entropy α p = h) :
    IsMinOn gaussianWidth {q | Law q ∧ entropy α q = h} p ↔
    (positiveMasses p).card ≤ 2 ∧ ∀ i j, p i < p j → ¬MassRepeated p (p j) := by
  refine ⟨hw.min_shape hp he,fun hs => ?_⟩
  have hh := (entropy_attainable_iff (NeZero.pos n) hw.order h).mp ⟨p,hp,he⟩
  obtain ⟨q,_,hq,eq,_,_,hb⟩ := gaussianWidth_extrema hw.order hh
  have hm : IsMinOn gaussianWidth {r | Law r ∧ entropy α r = h} q :=
    isMinOn_iff.mpr fun r hr => (hb r hr.1 hr.2).1
  obtain ⟨ht,hr⟩ := hw.min_shape hq eq hm
  obtain ⟨σ,hσ⟩ := near_orbit_hi hw.order hp hq (he.trans eq.symm) (hw.full hp he)
    (hw.full hq eq) hs.1 ht hs.2 hr
  have heq := (congrArg gaussianWidth hσ).trans (gaussianWidth_perm q σ)
  exact isMinOn_iff.mpr fun r h => heq.trans_le (isMinOn_iff.mp hm r h)

theorem DenseWindow.max_iff (hw : DenseWindow n α h D) (hp : Law p) (he : entropy α p = h) :
    IsMaxOn gaussianWidth {q | Law q ∧ entropy α q = h} p ↔
    (positiveMasses p).card ≤ 2 ∧ ∀ i j, p i < p j → ¬MassRepeated p (p i) := by
  refine ⟨hw.max_shape hp he,fun hs => ?_⟩
  have hh := (entropy_attainable_iff (NeZero.pos n) hw.order h).mp ⟨p,hp,he⟩
  obtain ⟨_,q,_,_,hq,eq,hb⟩ := gaussianWidth_extrema hw.order hh
  have hm : IsMaxOn gaussianWidth {r | Law r ∧ entropy α r = h} q :=
    isMaxOn_iff.mpr fun r hr => (hb r hr.1 hr.2).2
  obtain ⟨ht,hr⟩ := hw.max_shape hq eq hm
  obtain ⟨σ,hσ⟩ := near_orbit_lo hw.order hp hq (he.trans eq.symm) (hw.full hp he)
    (hw.full hq eq) hs.1 ht hs.2 hr
  have heq := (congrArg gaussianWidth hσ).trans (gaussianWidth_perm q σ)
  exact isMaxOn_iff.mpr fun r h => (isMaxOn_iff.mp hm r h).trans_eq heq.symm

theorem DenseWindow.unique (hw : DenseWindow n α h D) (hp : Law p) (he : entropy α p = h)
    (hq : Law q) (he' : entropy α q = h)
    (hm : (IsMinOn gaussianWidth {r | Law r ∧ entropy α r = h} p ∧
           IsMinOn gaussianWidth {r | Law r ∧ entropy α r = h} q) ∨
          (IsMaxOn gaussianWidth {r | Law r ∧ entropy α r = h} p ∧
           IsMaxOn gaussianWidth {r | Law r ∧ entropy α r = h} q)) :
    ∃ σ : Equiv.Perm (Fin n), p = q ∘ σ := by
  rcases hm with ⟨hp',hq'⟩|⟨hp',hq'⟩
  · obtain ⟨hp2,hps⟩ := hw.min_shape hp he hp'
    obtain ⟨hq2,hqs⟩ := hw.min_shape hq he' hq'
    exact near_orbit_hi hw.order hp hq (he.trans he'.symm) (hw.full hp he)
      (hw.full hq he') hp2 hq2 hps hqs
  obtain ⟨hp2,hps⟩ := hw.max_shape hp he hp'
  obtain ⟨hq2,hqs⟩ := hw.max_shape hq he' hq'
  exact near_orbit_lo hw.order hp hq (he.trans he'.symm) (hw.full hp he)
    (hw.full hq he') hp2 hq2 hps hqs

end Selection
