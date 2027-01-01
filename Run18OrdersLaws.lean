import Bound11Closed
import Bound11Failure
import FullSupport
import Run18Edges

/-! The three individual shape statements used in Theorem 17. -/
noncomputable section
open MeasureTheory ProbabilityTheory Real Set Filter
open scoped Topology
namespace Selection


variable {n : ℕ} [NeZero n] {a h : ℝ}

theorem orders18_support (ha : 1 < a) (hh : 0 < h) {p : Fin n → ℝ}
    (hp : Orbit11Opt true a h p) : ∀ i, 0 < p i :=
  gaussian_max_full_support hp.1 ha hh hp.2.1 (by simpa only [if_true] using hp.2.2)

theorem orders18_P (ht : triadOrder ≤ a) (hh : h ∈ Icc 0 (log n)) :
    ∃ P : Fin n → ℝ, Law P ∧ entropy a P = h ∧ Antitone P ∧
      (positiveSupport P).card = ⌈exp h⌉₊ ∧
      (TwoPattern P ⌈exp h⌉₊ 0 ∨ TwoPattern P (⌈exp h⌉₊-1) 1) ∧
      {q : Fin n → ℝ | Orbit11Opt false a h q} =
        range (fun σ : Equiv.Perm (Fin n) => P ∘ σ) := by
  obtain ⟨P,hp,he,ho,hc,hs,_,hq⟩ := gaussian_bound11_P ht hh
  refine ⟨P,hp,he,ho,hc,hs,?_⟩
  ext q
  simpa [Orbit11Opt,Set.mem_range,eq_comm] using hq q

theorem orders18_Q (ht : triadOrder ≤ a) (hh : h ∈ Ioo 0 (log n)) :
    ∃ Q : Fin n → ℝ, TwoPattern Q 1 (n-1) ∧
      {q : Fin n → ℝ | Orbit11Opt true a h q} =
        range (fun σ : Equiv.Perm (Fin n) => Q ∘ σ) := by
  obtain ⟨Q,_,hs,hq⟩ := gaussian_bound11_Q ht hh.1 hh.2
  refine ⟨Q,hs,?_⟩
  ext q
  simpa [Orbit11Opt,Set.mem_range,eq_comm] using hq q

theorem orders18_reversal (ha : 1 < a) (ht : a < triadOrder) :
    bound11Floor a ∈ Ioo 0 (log 3) ∧
    ∀ h ∈ Ico (bound11Floor a) (log 3), ∃ p q : Fin 3 → ℝ,
      Orbit11Opt true a h p ∧ smallEnd p ∧ ¬rankUpper p ∧
      Orbit11Opt false a h q ∧ rankUpper q ∧ ¬smallEnd q ∧
      gaussianWidth q < gaussianWidth p := by
  refine ⟨bound11_entropy_window ha ht,?_⟩
  intro h hh
  obtain ⟨p,q,⟨hp,ep,sp,mp,np⟩,⟨hq,eq,sq,mq,nq⟩,hl⟩ :=
    bound11_failure ha ht hh.1 hh.2
  exact ⟨p,q,⟨hp,ep,by simpa using mp⟩,sp,np,⟨hq,eq,by simpa using mq⟩,sq,nq,hl⟩

end Selection
