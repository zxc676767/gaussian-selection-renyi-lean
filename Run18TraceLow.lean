import Run18TraceAll
import Run18TraceWidth

/-! Binary formula on the open low entropy interval. The same upper
value is attained with a budget inequality or equality. -/
noncomputable section
open MeasureTheory ProbabilityTheory Real Set Filter
open scoped Topology
namespace Selection


variable {ψ : ℝ → ℝ} {n : ℕ} [NeZero n] {D h u : ℝ}

theorem trace18_pair (hn : 1 < n) (hd : 0 < D) (hs : Trace18 ψ)
    (hu : u ∈ Ioo (0:ℝ) (1/2)) :
    IsGreatest (bridge18Values D {p : Fin n → ℝ | Law p ∧ trace18S ψ p = trace18B ψ u})
      (D*bin18G u) ∧
    IsGreatest (bridge18Values D {p : Fin n → ℝ | Law p ∧ trace18S ψ p ≤ trace18B ψ u})
      (D*bin18G u) := by
  obtain ⟨h1,h2⟩ := trace18_width hn hs hu
  have he : bridge18Scale D * (√2*bin18G u) = D*bin18G u := by
    rw [bridge18Scale,← mul_assoc,div_mul_cancel₀ _ (by positivity)]
  rw [← he]
  exact ⟨(bridge18_opt hd (fun _ h => h.1) h1).1,(bridge18_opt hd (fun _ h => h.1) h2).1⟩

theorem trace18_low (hn : 1 < n) (hd : 0 < D) (hs : Trace18 ψ)
    (hh : h ∈ Ioo 0 (trace18Level ψ 2)) :
    ∃! u, u ∈ Ioo (0:ℝ) (1/2) ∧ trace18B ψ u = h ∧
      IsGreatest (bridge18Values D {p : Fin n → ℝ | Law p ∧ trace18S ψ p = h}) (D*bin18G u) ∧
      IsGreatest (bridge18Values D {p : Fin n → ℝ | Law p ∧ trace18S ψ p ≤ h}) (D*bin18G u) := by
  obtain ⟨u,⟨hu,he⟩,hx⟩ := trace18_unique hs hh
  refine ⟨u,⟨hu,he,?_⟩,fun t ht => hx t ⟨ht.1,ht.2.1⟩⟩
  rw [← he]
  exact trace18_pair hn hd hs hu

end Selection
