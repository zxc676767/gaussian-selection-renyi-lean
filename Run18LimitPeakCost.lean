import Run18LimitPeakBase
import Run18SplitGainResult

/-! Express the benefit of a split on every choice of labels. -/
noncomputable section
open Real Set Filter
open scoped Topology
namespace Selection


variable {c : ℕ} {p : Fin (c+1) → ℝ} {i j : Fin (c+1)} {m t : ℝ}

theorem limitpeak18_feasible (ht : 0 < t) (he : splitgain18M c t = m)
    (i : Fin (c+1)) : limitpeak18Split t i ∈ shiftpair18Set (c+1) m := by
  refine ⟨fun k => ?_,(limitpeak18_sum t i (fun x => x)).trans he⟩
  unfold limitpeak18Split
  split_ifs <;> positivity

theorem limitpeak18_diff (he : splitgain18M c t = m) (i : Fin (c+1)) :
    shiftpair18Cost (limitpeak18Split t i)-shiftpair18Cost (limitpeak18Equal c m) =
      splitgain18D c t := by
  rw [shiftpair18Cost,limitpeak18_sum,shiftpair18Cost,splitgain18D,splitgain18A,he]
  unfold limitpeak18Equal
  rw [Finset.sum_const,Finset.card_univ,Fintype.card_fin,nsmul_eq_mul,
    Nat.cast_add,Nat.cast_one]

theorem limitpeak18_tied (t : ℝ) (i j : Fin (c+1)) :
    shiftpair18Cost (limitpeak18Split t i) = shiftpair18Cost (limitpeak18Split t j) :=
  (limitpeak18_sum t i shiftpair18F).trans (limitpeak18_sum t j shiftpair18F).symm

end Selection
