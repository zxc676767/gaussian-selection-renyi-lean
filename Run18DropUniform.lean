import Run18DropCompare

/-! Uniform over the ambient dimension. The same pair of entropy levels
attains the leading order for every choice of the two minimizers. -/
noncomputable section
open Real Set Filter
open scoped Topology
namespace Selection

theorem drop18_uniform {δ : ℝ} (hδ : 0 < δ) :
    ∀ᶠ b in 𝓝[>] (0:ℝ), 0 < rare18H b ∧ rare18H b < drop18H ∧
    ∀ (n : ℕ) [NeZero n], 1 < n →
      IsGreatest (drop18Set n b) (drop18D n b) ∧
      |2*b*log (drop18D n b)-drop18L (2*b*log n)| < δ ∧
      (∃ p q : Fin n → ℝ, Orbit11Opt false (1+b) (rare18H b) p ∧
        Orbit11Opt false (1+b) drop18H q) ∧
      ∀ p q : Fin n → ℝ, Orbit11Opt false (1+b) (rare18H b) p →
        Orbit11Opt false (1+b) drop18H q →
        |2*b*log (drop18Ratio p q)-drop18L (2*b*log n)| < δ := by
  filter_upwards [drop18_ready (show 0 < δ/3 by positivity)] with b s
  refine ⟨s.early,s.late,?_⟩
  intro n inst hn
  obtain ⟨p,q,hp,hq,_⟩ := s.sample hn
  have hh := s.bound hn
  rw [show 3*(δ/3) = δ by ring] at hh
  refine ⟨drop18_max s.pos hn,hh,⟨p,q,hp,hq⟩,?_⟩
  intro p q hp hq
  have hu := s.comparison (n := n) (x := drop18Ratio p q)
    ⟨_,_,p,q,s.early,s.late,drop18_mid.2.le.trans (drop18_log hn),hp,hq,rfl⟩
  change |2*b*log (drop18Ratio p q)-drop18L (floor18U n b)| < δ
  exact abs_lt.mpr ⟨by linarith only [s.lower hp hq],by linarith only [hu,hδ]⟩

end Selection
