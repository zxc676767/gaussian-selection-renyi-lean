import Run18ShannonInverse
import Run18ShannonRatio

/-! The sharp Shannon value as a function of the entropy, with the
right-hand limit at zero and the diameter included. -/
noncomputable section
open Real Set Filter
open scoped Topology
namespace Selection


theorem shannon18_limit {D : ℝ} (hd : 0 < D) :
    Tendsto (fun h => shannon18V D h / (D * √2 * h / √(log (1/h)))) (𝓝[>] 0) (𝓝 1) := by
  refine ((shannon18_quotient hd).comp shannon18_infinity).congr' ?_
  filter_upwards [shannon18_small] with h hh
  rw [Function.comp_apply,shannon18R,shannon18V,(shannon18_parameter hh).2]

theorem shannon18_optimum {n : ℕ} [NeZero n] {D : ℝ} (hn : 1 < n) (hd : 0 < D) :
    ∃ v : ℝ → ℝ, (∀ h ∈ Ioo 0 (log 2),
        IsGreatest (bridge18Values D {p : Fin n → ℝ | Law p ∧ mix18H p = h}) (v h) ∧
        IsGreatest (bridge18Values D {p : Fin n → ℝ | Law p ∧ mix18H p ≤ h}) (v h)) ∧
      Tendsto (fun h => v h / (D * √2 * h / √(log (1/h)))) (𝓝[>] 0) (𝓝 1) :=
  ⟨shannon18V D, fun _ hh => shannon18_best hn hd hh, shannon18_limit hd⟩

end Selection
