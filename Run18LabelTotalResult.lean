import Run18LabelTotalSupport

/-! The moment count gives the cardinality of the full labelled optimizer set, and its restriction to any support size. -/
noncomputable section
open Real Set Filter
open scoped Topology
namespace Selection

variable {n k l m : ℕ} {α h u d : ℝ}

variable {upper : Bool} {p : Fin n → ℝ} [NeZero n]

def labeltotal18All (upper : Bool) (n : ℕ) (α h : ℝ) :=
  ∑ b ∈ newtonrows18Keys n, labelorbit18Count upper n b.1 b.2.1 b.2.2 α h

theorem labeltotal18_all (ha : 1 < α) (hh : h ∈ Icc 0 (log n)) (upper : Bool) :
    labeltotal18All upper n α h = (rootfull18Laws upper n α h).card := by
  have he := labeltotal18_sum ha hh upper (fun _ => (1 : ℕ))
    (fun _ _ _ => (1 : ℕ)) (fun _ _ _ _ _ _ => rfl)
  simpa only [labeltotal18All,Finset.sum_const,smul_eq_mul,mul_one] using he.symm

theorem labeltotal18_result (ha : 1 < α) (hh : h ∈ Icc 0 (log n)) (upper : Bool) :
    labeltotal18All upper n α h = {p : Fin n → ℝ | Orbit11Opt upper α h p}.ncard ∧
    ∀ r, labeltotal18By upper n r α h =
      {p : Fin n → ℝ | Orbit11Opt upper α h p ∧ (positiveSupport p).card = r}.ncard := by
  constructor
  · rw [labeltotal18_all ha hh,← Set.ncard_coe_Finset]
    apply congrArg Set.ncard
    ext p
    exact rootfull18_result ha hh
  intro r
  rw [labeltotal18_support ha hh,← Set.ncard_coe_Finset]
  apply congrArg Set.ncard
  ext p
  rw [Finset.mem_coe,Finset.mem_filter,rootfull18_result ha hh,Set.mem_setOf_eq]

end Selection
