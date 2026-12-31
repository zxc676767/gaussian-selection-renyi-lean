import Bound11Upper
import Bound11Failure
import Bound11Closed

noncomputable section
open Set Real MeasureTheory ProbabilityTheory Filter
open scoped Topology
namespace Selection

open SharpGap
variable {n : ℕ} [NeZero n] {α h : ℝ} {p : Fin n → ℝ}

/-- Above the four-label bound, every nonexceptional dimension has a unique upper orbit. -/
theorem gaussian_bound11_max_except (ha : 1.23 ≤ α) (hn : n ≠ 3) (hh : 0 < h)
    (hp : Law p) (he : entropy α p = h) :
    IsMaxOn gaussianWidth {r | Law r ∧ entropy α r = h} p ↔ (∀ i, 0 < p i) ∧ rankUpper p :=
  slide11_phase_max_iff (by linarith) hh slide11_closed ha (fun h => (hn h).elim) hp he

theorem gaussian_bound11_min_large (ha : 1.23 ≤ α) (hh : log 3 ≤ h)
    (hp : Law p) (he : entropy α p = h) :
    IsMinOn gaussianWidth {r | Law r ∧ entropy α r = h} p ↔ smallEnd p :=
  bound11_upper_min_iff slide11_closed ha hh hp he

theorem gaussian_bound11_min_small (ha : 1.23 ≤ α) (hh : h ≤ log 3)
    (hp : Law p) (he : entropy α p = h)
    (hm : IsMinOn gaussianWidth {q | Law q ∧ entropy α q = h} p) :
    (positiveSupport p).card ≤ 3 :=
  bound11_low_dim slide11_closed ha hp he hh hm

theorem gaussian_bound11_min_swap (ha : 1.23 ≤ α) (ht : α < triadOrder)
    (hh : bound11Floor α ≤ h) (hu : h < log 3) (hp : Law p) (he : entropy α p = h) :
    IsMinOn gaussianWidth {q | Law q ∧ entropy α q = h} p ↔ TwoPattern p 1 2 :=
  bound11_low_iff slide11_closed ha ht hh hu hp he

theorem gaussian_bound11_min_swap_orbit (hn : 3 ≤ n) (ha : 1.23 ≤ α) (ht : α < triadOrder)
    (hh : bound11Floor α ≤ h) (hu : h < log 3) :
    ∃ Q : Fin n → ℝ, Law Q ∧ entropy α Q = h ∧ TwoPattern Q 1 2 ∧
      ∀ p : Fin n → ℝ,
        (Law p ∧ entropy α p = h ∧ IsMinOn gaussianWidth {r | Law r ∧ entropy α r = h} p) ↔
          ∃ σ : Equiv.Perm (Fin n), p = Q ∘ σ := by
  have hα : 1 < α := by linarith
  have hu' := log_le_log (by norm_num : (0:ℝ) < 3) (by exact_mod_cast hn : (3:ℝ) ≤ n)
  have hv : h ∈ Icc 0 (log n) :=
    ⟨(bound11_entropy_window hα ht).1.le.trans hh,hu.le.trans hu'⟩
  obtain ⟨Q,_,hp,he,_,_,hb⟩ := gaussianWidth_extrema hα hv
  have hp' := bound11_low_label slide11_closed ha ht hh hu hp he
    (isMinOn_iff.mpr fun r hr => (hb r hr.1 hr.2).1)
  refine ⟨Q,hp,he,hp',fun p => ⟨?_,?_⟩⟩
  · rintro ⟨hq,eq,hmin⟩
    exact bound11_Q3_orbit hα hq hp (eq.trans he.symm)
      (bound11_low_label slide11_closed ha ht hh hu hq eq hmin) hp'
  rintro ⟨σ,rfl⟩
  have eq := (entropy_permute α Q σ).trans he
  exact ⟨law_permute hp σ,eq,(gaussian_bound11_min_swap ha ht hh hu (law_permute hp σ) eq).mpr
    (hp'.perm σ)⟩

end Selection
