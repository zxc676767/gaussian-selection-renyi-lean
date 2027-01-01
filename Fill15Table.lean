import Fill15Rule
import List12Finite

noncomputable section
open Real Set
namespace Selection

/-- An index is compared with every feasible index up to the cutoff.
Equal scores are retained. Only endpoint scores enter this test. -/
def Fill15Win (n : ℕ) (α h : ℝ) (r : ℕ) :=
  let d := min n (band15Cap α h)
  List12Slot d h r ∧ ∀ s, List12Slot d h s → list12Endpoints α h r ≤ list12Endpoints α h s

variable {n r : ℕ} [NeZero n] {α h : ℝ} {p : Fin n → ℝ}

theorem fill15_support (han : Node12Analytic) (hc : Node12Rounding) (ha : 1 < α) :
    (∃ p : Fin n → ℝ, Orbit11Opt false α h p ∧ (positiveSupport p).card = r) ↔
      Fill15Win n α h r :=
  (node12_support han hc ha).symm.trans (fill15_rule (node12_pure han hc ha) ha)

theorem fill15_indices (han : Node12Analytic) (hc : Node12Rounding) (ha : 1 < α)
    (hh : 0 < h) :
    r ∈ Orbit11Supports false n α h ↔
      let d := min n (band15Cap α h)
      ⌈exp h⌉₊ ≤ r ∧ r ≤ d ∧
        ∀ s : ℕ, ⌈exp h⌉₊ ≤ s → s ≤ d → list12Endpoints α h r ≤ list12Endpoints α h s := by
  rw [orbit11_supports_iff ha,fill15_support han hc ha]
  simp only [Fill15Win,list12_slot_iff hh,and_assoc,and_imp]

theorem fill15_distribution (han : Node12Analytic) (hc : Node12Rounding) (ha : 1 < α) :
    Orbit11Opt false α h p ↔
      ∃ k m, ∃ S : Orbit11Strip false n k 0 m h,
        Fill15Win n α h (k+0+m) ∧
        orbit11Track k 0 m α h (1/2) = list12Endpoints α h (k+0+m) ∧
        ∃ σ : Equiv.Perm (Fin n), p = orbit11Point α h (1/2) S.1 ∘ σ := by
  rw [node12_distribution han hc ha]
  simp only [Fill15Win,fill15_rule (node12_pure han hc ha) ha]

theorem fill15_dimension (han : Node12Analytic) (hc : Node12Rounding) (ha : 1 < α)
    (hh : h ∈ Icc 0 (log n)) :
    ∃ r, Fill15Win n α h r ∧ ∀ p : Fin n → ℝ, Law p → entropy α p = h →
      ((IsMinOn gaussianWidth {q | Law q ∧ entropy α q = h} p ↔
        gaussianWidth p = list12Endpoints α h r) ∧
       (IsMaxOn gaussianWidth {q | Law q ∧ entropy α q = h} p ↔
        gaussianWidth p = list12UpperValue n α h)) := by
  obtain ⟨q,hq⟩ := orbit11_min_achieved ha hh
  have hw := (fill15_support han hc ha).mp ⟨q,hq,rfl⟩
  have hv := (list12_cover ha hq).2
  rw [fill15_cost (node12_pure han hc ha) ha] at hv
  refine ⟨_,hw,fun p hp he => ?_⟩
  rw [hv,list12_upper_value]
  exact ⟨orbit11_min_test ha hp he,orbit11_max_test ha hp he⟩

end Selection