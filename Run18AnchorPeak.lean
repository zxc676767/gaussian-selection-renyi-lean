import Run18AnchorCriterion
import Run18AnchorBlock

/-! The open endpoint and the inclusive test are different at a
strict peak. Below we extract an actual finite failing dimension. -/
noncomputable section
open Real Set Filter
open scoped Topology
namespace Selection


variable {n : ℕ} {b : ℝ}

theorem anchor18_failure (hb : 0 < b) (hn : 2 ≤ n)
    (hs : Anchor18Start n (1+b)) (hp : envelope18Peak n ≤ b) :
    ∃ i ∈ Icc 2 n, ¬ Terminal18Good i b := by
  by_contra! h
  exact (anchor18_need hb hn h hs).not_le (by linarith only [hp])

theorem anchor18_at_peak (hn : 2 ≤ n)
    (hs : relay18End n < 1+envelope18Peak n)
    (hp : n = 2 ∨ 1+envelope18Peak n ≤ relay18End (n-1)) :
    ∃ i ∈ Icc 2 n, ¬ Terminal18Good i (envelope18Peak n) := by
  exact anchor18_failure (envelope18_positive hn) hn ⟨hs,hp⟩ le_rfl

theorem anchor18_finite (hb : 0 < b) :
    (∀ n ≥ 2, Terminal18Good n b) ↔
    ∀ i ∈ Finset.Icc 2 (terminal18Cap b), Anchor18Check i (1+b) := by
  rw [terminal18_finite hb le_rfl]
  simpa only [Finset.mem_Icc,mem_Icc] using (anchor18_prefix (n := terminal18Cap b) hb)

end Selection
