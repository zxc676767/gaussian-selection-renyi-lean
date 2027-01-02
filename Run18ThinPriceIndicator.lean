import Run18ThinPriceWin

/-! An almost sure comparison between the binary tail event and the actual selection rule. -/
noncomputable section
open Real Set Filter MeasureTheory ProbabilityTheory
open scoped Topology
namespace Selection

variable {n : ℕ} {p c : Fin n → ℝ} {i j k : Fin n} {L t z x s : ℝ}

theorem thinprice18_indicator [NeZero n] (hp : Law p) (hi : i ∈ star18Set p j)
    (hL : 0 ≤ L) (hg : c j - c i ≤ L) (hc : ∀ k ∈ star18Set p j, c k ≤ c i) :
    ∀ᵐ v ∂gaussianSpace n, {v : Fin n → ℝ | v j - v i < -L}.indicator (fun _ => (1:ℝ)) v ≤
      {v | rule p (fun i v => v i) c v = i}.indicator (fun _ => (1:ℝ)) v +
        thinprice18S p j i L v := by
  obtain ⟨r,hr⟩ := active_exists hp
  filter_upwards [rule_wins (canonical_scores n).2.2 hr c] with v hv
  have hs : 0 ≤ thinprice18S p j i L v :=
    Finset.sum_nonneg fun _ _ => thinprice18_nonneg _ _ _ _ _
  by_cases hw : rule p (fun i v => v i) c v = i
  · rw [Set.indicator_of_mem (show v ∈ {v | rule p (fun i v => v i) c v = i} from hw)]
    rw [Set.indicator]
    split <;> linarith only [hs]
  rw [Set.indicator_of_not_mem (show v ∉ {v | rule p (fun i v => v i) c v = i} from hw),zero_add]
  by_cases hb : v j - v i < -L
  · rw [Set.indicator_of_mem (show v ∈ {v : Fin n → ℝ | v j - v i < -L} from hb)]
    exact thinprice18_win hi hL hg hc hv hb hw
  rwa [Set.indicator_of_not_mem (show v ∉ {v : Fin n → ℝ | v j - v i < -L} from hb)]

end Selection
