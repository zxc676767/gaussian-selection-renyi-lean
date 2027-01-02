import Run18ShannonLimit
import Run18ShannonCompare

/-! Corollary 16. A sharp comparison on every feasible level, the
low-entropy value and the small-entropy equivalence for Shannon entropy. -/
noncomputable section
open Real Set Filter
open scoped Topology
namespace Selection


theorem corollary16 {n : ℕ} [NeZero n] {D : ℝ} (hd : 0 ≤ D) :
    (∀ ψ : ℝ → ℝ, Trace18 ψ → ∀ h ∈ Icc 0 (trace18Level ψ n),
      let S := {p : Fin n → ℝ | Law p ∧ trace18S ψ p = h}
      ∃ w, IsGreatest (gaussianWidth '' S) w ∧
        IsGreatest (bridge18Values D S) (bridge18Scale D * w)) ∧
    (1 < n → ∀ ψ : ℝ → ℝ, Trace18 ψ → ∀ h ∈ Ioo 0 (trace18Level ψ 2),
      ∃! u, u ∈ Ioo (0:ℝ) (1/2) ∧ trace18B ψ u = h ∧
        IsGreatest (bridge18Values D {p : Fin n → ℝ | Law p ∧ trace18S ψ p = h}) (D*bin18G u) ∧
        IsGreatest (bridge18Values D {p : Fin n → ℝ | Law p ∧ trace18S ψ p ≤ h}) (D*bin18G u)) ∧
    (1 < n → 0 < D → ∃ v : ℝ → ℝ, (∀ h ∈ Ioo 0 (log 2),
        IsGreatest (bridge18Values D {p : Fin n → ℝ | Law p ∧ mix18H p = h}) (v h) ∧
        IsGreatest (bridge18Values D {p : Fin n → ℝ | Law p ∧ mix18H p ≤ h}) (v h)) ∧
      Tendsto (fun h => v h / (D * √2 * h / √(log (1/h)))) (𝓝[>] 0) (𝓝 1)) :=
  ⟨fun _ hs _ hh => shannon18_level hd hs hh,
   fun hn _ hs _ hh => shannon18_low hn hd hs hh,
   fun hn h => shannon18_optimum hn h⟩

end Selection
