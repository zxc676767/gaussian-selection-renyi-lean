import Fill15Selection
import Fill15Strict

/-! Correspondence with Theorem 180 and the two endpoint scores in
dimension three. The diagonal test in Theorem 198 is a different claim. -/
noncomputable section
open Set Real
namespace Selection

theorem theorem180 {n : ℕ} [NeZero n] {α h : ℝ} {p : Fin n → ℝ}
    (ha : 1 < α) (hp : Law p) (he : entropy α p = h) :
    (α-1 ≤ 1/4 → Full10Stationary α h p → (positiveMasses p).card = 3 →
      ¬ IsLocalMinOn gaussianWidth (full10Face α h p) p) ∧
    (IsMinOn gaussianWidth {q | Law q ∧ entropy α q = h} p →
      (positiveMasses p).card ≤ 2) := by
  refine ⟨?_,gaussian15_global ha hp he⟩
  intro _ _ h3 hm
  have hb := gaussian15_local ha hp he hm
  omega

variable {α h : ℝ} {p : Fin 3 → ℝ}

theorem gaussian15_three_end (ha : 1 < α) (hh : h ∈ Ioo 0 (log 3)) :
    orbit11Answer false 3 α h = orbit11End3 α h := by
  refine le_antisymm ((orbit11_three_end hh).mp (orbit11_min_benchmark ha)) ?_
  have H : Orbit11Benchmark 3 α h (orbit11End3 α h) :=
    (orbit11_three_end hh).mpr le_rfl
  exact H.bound ha ⟨hh.1.le,by simpa using hh.2.le⟩ (gaussian15_no_exception ha)

theorem gaussian15_three_test (ha : 1 < α) (hh : h ∈ Ioo 0 (log 3))
    (hp : Law p) (he : entropy α p = h) :
    IsMinOn gaussianWidth {q | Law q ∧ entropy α q = h} p ↔
      gaussianWidth p = orbit11End3 α h := by
  rw [orbit11_min_test ha hp he,gaussian15_three_end ha hh]

/-- The comparison works on the entire positive entropy interval below
log 3, even at the entropy of the two-label uniform law. -/
theorem gaussian15_three_strict (ha : 1 < α) (hh : h ∈ Ioo 0 (log 3))
    (hp : Law p) (he : entropy α p = h) (ht : 2 < (positiveMasses p).card) :
    orbit11End3 α h < gaussianWidth p := by
  rw [← gaussian15_three_end ha hh]
  exact gaussian15_strict ha hp he ht

end Selection