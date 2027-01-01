import Upper17Finite
import Upper17Length

noncomputable section
open Set Real
namespace Selection
variable {n : ℕ} [NeZero n] {α h : ℝ}

/-- The length formula cannot vanish for any admissible interior input. -/
theorem upper17_length_pos (ha : 1 < α) (hh : h ∈ Ioo 0 (log n)) :
    0 < upper17Length n α h := by
  rw [upper17_length ha hh]
  exact half_pos (upper17_positive ha hh)

theorem upper17_layer_eq (ha : 1 < α) (hh : h ∈ Ioo 0 (log n)) :
    upper17Layer n α h = upper17Stop n α h := by
  rw [upper17Layer,upper17_length ha hh,upper17Stop,div_div_eq_mul_div,one_mul]

theorem upper17_layer_pos (ha : 1 < α) (hh : h ∈ Ioo 0 (log n)) :
    0 < upper17Layer n α h :=
  Nat.ceil_pos.mpr (one_div_pos.mpr (upper17_length_pos ha hh))

/-- A stopping index defined entirely by the input, using exact real
integrals and comparisons. It need not be the first successful layer. -/
theorem upper17_all (ha : 1 < α) (hh : h ∈ Ioo 0 (log n)) {d : ℕ}
    (hd : upper17Layer n α h ≤ d) :
    upper16All n α h d = {p : Fin n → ℝ | Orbit11Opt true α h p} :=
  upper17_recover ha hh ((upper17_layer_eq ha hh).symm.trans_le hd)

theorem upper17_list (ha : 1 < α) (hh : h ∈ Ioo 0 (log n)) :
    ∃ L : Finset (Fin n → ℝ),
      L.card ≤ (⌈exp h⌉₊-1)*2*upper17Layer n α h ∧
      ∀ p : Fin n → ℝ, Orbit11Opt true α h p ↔
        ∃ q ∈ L, ∃ σ : Equiv.Perm (Fin n), p = q ∘ σ := by
  refine ⟨upper16Net n α h (upper17Layer n α h),upper16_net_card _ _ _ _,fun p => ?_⟩
  exact Set.ext_iff.mp (upper17_all ha hh le_rfl).symm p

end Selection