import Run18MixSharp
import Run18BarrierTail

/-! The binary competitor is independent of the Rényi order. -/
noncomputable section
open Real Set
namespace Selection

theorem barrier18_constant :
    √2 * bin18G (1/2) = bin18Lambda * log 2 ∧
    bin18Lambda * log 2 = √2 * barrier18C := by
  have he := (bin18_chord (p := 1/2) (by constructor <;> norm_num)).2.mpr
    (Or.inr (Or.inl rfl))
  have ht : bin18H (1/2) = log 2 := by
    unfold bin18H
    rw [show 1-1/2 = (1/2:ℝ) by norm_num,Real.log_div (by norm_num) (by norm_num),log_one]
    ring
  rw [ht] at he
  refine ⟨he,he.symm.trans ?_⟩
  have hz : gaussianPhi 0 = 1/2 := by
    have h := triad_phi_add_neg 0
    rw [neg_zero] at h
    linarith
  rw [←hz,bin18_profile,barrier18_pdf]
  simp

theorem barrier18_pair {n : ℕ} [NeZero n] (hn : 1 < n) {a : ℝ} (ha : 1 < a) :
    ∃ p : Fin n → ℝ, Law p ∧ entropy a p = log 2 ∧
      gaussianWidth p = bin18Lambda * log 2 := by
  let i : Fin n := ⟨0,by omega⟩
  let j : Fin n := ⟨1,hn⟩
  have hij : i ≠ j := by intro h;have he := congrArg Fin.val h;exact Nat.zero_ne_one he
  let p : Fin n → ℝ := mix18P (1/2) (Pi.single i 1) (Pi.single j 1)
  have hb : (1/2:ℝ) ∈ Ioo (0:ℝ) 1 := by constructor <;> norm_num
  have hp : Law p := mix18_law (mix18_atom i).1 (mix18_atom j).1 (Ioo_subset_Icc_self hb)
  have hh (k) (hk : k ∈ positiveSupport p) : p k = 1/2 := by
    have ht := (mix18_mem (mix18_atom i).1 (mix18_atom j).1 hb k).mp
      (mem_positiveSupport.mp hk)
    rcases ht with h|h
    · have hk' := mem_positiveSupport.mpr h
      rw [(mix18_atom i).2,Finset.mem_singleton] at hk'
      subst k
      simp [p,mix18P,Pi.single_eq_of_ne hij]
    have hk' := mem_positiveSupport.mpr h
    rw [(mix18_atom j).2,Finset.mem_singleton] at hk'
    subst k
    simp [p,mix18P,Pi.single_eq_of_ne hij.symm]
    norm_num
  have hc := mix18_count hp hh
  have he := (entropy_eq_log_support_iff hp ha).mpr (fun k hk => by rw [hh k hk,hc];norm_num)
  rw [hc,Nat.cast_ofNat] at he
  exact ⟨p,hp,he,(mix18_binary hij hb).1.trans barrier18_constant.1⟩

end Selection
