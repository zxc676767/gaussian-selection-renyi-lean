import Run18RateSlopeTangent

/-! On a fixed simplex the correction functional is strictly maximal at the flat vector. This is the finite entropy inequality in the coordinates used for width comparisons. -/
noncomputable section
open Real Set Filter
open scoped Topology
namespace Selection

variable {ι : Type*} {F : Filter ι} {b : ι → ℝ} {u h x t y m s : ℝ}

variable {n : ℕ} {p : Fin (n+1) → ℝ} {j : Fin (n+1)}

variable {r g f : ι → ℝ} {N : ι → ℕ}

variable {a ε : ℝ} {l : ℕ}

variable {P Q : ι → Fin (n+1) → ℝ} {J L : ι → Fin (n+1)}
variable {v w : Fin n → ℝ}

theorem rateslope18_strict (hv : v ∈ shiftpair18Set n m)
    (hw : w ∈ shiftpair18Set n m) (hy : 0 < y) (he : ∀ k, w k = y) (hn : v ≠ w) :
    ratewidth18P v < ratewidth18P w := by
  obtain ⟨k,hk⟩ := Function.ne_iff.mp hn
  have hs : (∑ i, ratecost18P (v i)) < ∑ i, (ratecost18P (w i) - log y * (v i - w i)) := by
    refine Finset.sum_lt_sum ?_ ⟨k,Finset.mem_univ k,?_⟩
    · intro i _
      rw [he i]
      exact rateslope18_bound hy (hv.1 i)
    rw [he k]
    exact rateslope18_tangent hy (hv.1 k) (by rwa [he k] at hk)
  rw [Finset.sum_sub_distrib,← Finset.mul_sum,Finset.sum_sub_distrib,hv.2,hw.2,
    sub_self,mul_zero,sub_zero] at hs
  exact hs

theorem rateslope18_cont : Continuous (ratewidth18P (n:=n)) :=
  continuous_finset_sum _ fun k _ => ratecost18_cont.comp (continuous_apply k)

end Selection
