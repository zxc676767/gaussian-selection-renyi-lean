import Bound11Failure
import Slide11Orbits

noncomputable section
open Set Real MeasureTheory ProbabilityTheory Filter
open scoped Topology
namespace Selection

open SharpGap
variable {n : ℕ} [NeZero n] {α h : ℝ} {p : Fin n → ℝ}

def Bound11Bottom (α : ℝ) : Prop :=
  ∀ {m : ℕ} [NeZero m] {q : Fin m → ℝ} {h : ℝ}, Law q → entropy α q = h →
    IsMinOn gaussianWidth {r | Law r ∧ entropy α r = h} q → smallEnd q

def Bound11Top (α : ℝ) : Prop :=
  ∀ {m : ℕ} [NeZero m] {q : Fin m → ℝ} {h : ℝ}, Law q → entropy α q = h → 0 < h →
    IsMaxOn gaussianWidth {r | Law r ∧ entropy α r = h} q → rankUpper q

theorem bound11_necessary (ha : 1 < α) (h : Bound11Bottom α ∨ Bound11Top α) :
    triadOrder ≤ α := by
  by_contra! ht
  obtain ⟨hl,hu⟩ := bound11_entropy_window ha ht
  obtain ⟨p,q,⟨hp,ep,_,hM,hn⟩,⟨hq,eq,_,hm,hs⟩,_⟩ := bound11_failure ha ht le_rfl hu
  exact h.elim (fun H => hs (H hq eq hm)) (fun H => hn (H hp ep hl hM))

theorem bound11_high (hs : Slide11Span (-30000000) 30000000) (h3 : RankThree triadOrder)
    (ht : triadOrder ≤ α) (hp : Law p) (he : entropy α p = h) :
    (IsMinOn gaussianWidth {r | Law r ∧ entropy α r = h} p ↔ smallEnd p) ∧
    (0 < h → (IsMaxOn gaussianWidth {r | Law r ∧ entropy α r = h} p ↔
      (∀ i, 0 < p i) ∧ rankUpper p)) := by
  have ha : 1 < α := by linarith only [ht,triad_interval.1]
  have hk : 1.23 ≤ α := by linarith only [ht,triad_interval.1]
  have hr : ∃ γ, 1 < γ ∧ γ ≤ α ∧ RankThree γ :=
    ⟨triadOrder,by linarith only [triad_interval.1],ht,h3⟩
  exact ⟨slide11_phase_min_iff ha hs hk hr hp he,
    fun hh => slide11_phase_max_iff ha hh hs hk (fun _ => hr) hp he⟩

theorem bound11_exact (hs : Slide11Span (-30000000) 30000000) (h3 : RankThree triadOrder)
    (ha : 1 < α) : (Bound11Bottom α ↔ triadOrder ≤ α) ∧ (Bound11Top α ↔ triadOrder ≤ α) := by
  constructor
  · refine ⟨fun h => bound11_necessary ha (Or.inl h),?_⟩
    intro ht m hm q r hq he hmin
    exact (bound11_high hs h3 ht hq he).1.mp hmin
  refine ⟨fun h => bound11_necessary ha (Or.inr h),?_⟩
  intro ht m hm q r hq he hh hmax
  exact (((bound11_high hs h3 ht hq he).2 hh).mp hmax).2

end Selection
