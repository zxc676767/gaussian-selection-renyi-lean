import Run18LabelTotalPartition
import Run18LabelOrbitResult

/-! Sum any statistic constant on a multiplicity row. The multiplicity of the summand is obtained from the bounded integral rule. -/
noncomputable section
open Real Set Filter
open scoped Topology
namespace Selection

variable {n k l m : ℕ} {α h u d : ℝ}

variable {upper : Bool} {p : Fin n → ℝ} [NeZero n]

theorem labeltotal18_sum {A : Type*} [AddCommMonoid A]
    (ha : 1 < α) (hh : h ∈ Icc 0 (log n)) (upper : Bool)
    (f : (Fin n → ℝ) → A) (g : ℕ → ℕ → ℕ → A)
    (he : ∀ p : Fin n → ℝ, Orbit11Opt upper α h p →
      ∀ k l m, Orbit11Pattern p k l m → f p = g k l m) :
    ∑ p ∈ rootfull18Laws upper n α h, f p =
      ∑ b ∈ newtonrows18Keys n,
        labelorbit18Count upper n b.1 b.2.1 b.2.2 α h • g b.1 b.2.1 b.2.2 := by
  classical
  rw [labeltotal18_partition ha hh,Finset.sum_biUnion
    (fun _ _ _ _ hne => labeltotal18_disjoint hne)]
  refine Finset.sum_congr rfl fun b _ => ?_
  rcases b with ⟨k,l,m⟩
  change (∑ p ∈ labelorbit18Row upper n k l m α h, f p) =
    labelorbit18Count upper n k l m α h • g k l m
  rw [labelorbit18_result ha hh,← Finset.sum_const]
  refine Finset.sum_congr rfl fun p hp => ?_
  have ht := (labelorbit18_mem ha hh).mp hp
  exact he p ht.1 k l m ht.2

end Selection
