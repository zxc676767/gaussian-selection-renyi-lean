import Run18BandTestStation
import Run18BandTestSplit

/-! All three exclusion statements for the same selected pair. -/
noncomputable section
open Real Set Filter
open scoped Topology
namespace Selection


variable {n : ℕ} {p v : Fin n → ℝ} {i j k : Fin n} {a h x u T η : ℝ}

variable [NeZero n]

theorem PriceSolution.bandtest18_joint (hs : PriceSolution a h p v) (hn : 3 ≤ n)
    (ha : 1 < a) (hh : h ∈ Ioo 0 (log 2)) :
    ∃ i j, BandTest18Pair p a h i j ∧
      (∀ k, p k = p i → k = i) ∧
      (BandTest18Large n a h → (∀ k, k ≠ i → 0 < p k → p k = p j) ∧
        (IsMinOn gaussianWidth {q | Law q ∧ entropy a q = h} p →
          ∀ k, p k = p j → k = j)) ∧
      (BandTest18Small n a h → IsMaxOn gaussianWidth {q | Law q ∧ entropy a q = h} p →
        ∀ k, p k = p j → k = j) := by
  obtain ⟨i,j,H⟩ := bandtest18_choose hn hs.law ha hs.level hh
  exact ⟨i,j,H,fun _ => H.unique,
    fun hg => ⟨fun _ => hs.bandtest18_station hn ha hh H hg,
      fun hm _ => hs.bandtest18_min hn ha hh H hg hm⟩,
    fun hg hm _ => hs.bandtest18_max hn ha hh H hg hm⟩

end Selection
