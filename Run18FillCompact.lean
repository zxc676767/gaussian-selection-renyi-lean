import Run18ShiftPairVector

/-! Existence for the limiting comparison on the closed mass simplex. -/
noncomputable section
open Real Set Filter
open scoped Topology
namespace Selection


variable {d r : ℕ} {p q : Fin d → ℝ} {m : ℝ} {s : Finset (Fin d)}

theorem fill18_compact (d : ℕ) (m : ℝ) : IsCompact (shiftpair18Set d m) := by
  have he : shiftpair18Set d m =
      Icc (0 : Fin d → ℝ) (fun _ => m) ∩ {p | ∑ i, p i = m} := by
    ext p
    constructor
    · intro h
      refine ⟨⟨h.1,fun i => ?_⟩,h.2⟩
      exact (Finset.single_le_sum (f := p) (fun k _ => h.1 k)
        (Finset.mem_univ i)).trans_eq h.2
    exact fun h => ⟨h.1.1,h.2⟩
  rw [he]
  have hc : Continuous (fun p : Fin d → ℝ => ∑ i, p i) :=
    continuous_finset_sum _ (fun i _ => continuous_apply i)
  exact isCompact_Icc.inter_right (isClosed_eq hc continuous_const)

theorem fill18_continuous (d : ℕ) :
    Continuous (shiftpair18Cost : (Fin d → ℝ) → ℝ) :=
  continuous_finset_sum _ (fun i _ => shiftpair18_continuous.comp (continuous_apply i))

theorem fill18_const [NeZero d] (hm : 0 < m) :
    (fun _ : Fin d => m/d) ∈ shiftpair18Set d m := by
  refine ⟨fun _ => by positivity,?_⟩
  rw [Finset.sum_const,Finset.card_univ,Fintype.card_fin,nsmul_eq_mul,
    mul_div_cancel₀ _ (Nat.cast_ne_zero.mpr (NeZero.ne d) : (d:ℝ) ≠ 0)]

end Selection
