import Run18RateTransferUp

/-! Exact dichotomy in dimension, including ties. Either the optimum is unchanged and the smaller set is obtained by truncation, or the minimum decreases strictly and every winning support exceeds the previous dimension. -/
noncomputable section
open Real Set Filter
open scoped Topology
namespace Selection

variable {ι : Type*} {F : Filter ι} {b : ι → ℝ} {u h x t y m s : ℝ}

variable {n : ℕ} {p : Fin (n+1) → ℝ} {j : Fin (n+1)}

variable {r g f : ι → ℝ} {N : ι → ℕ}

variable {a ε : ℝ} {l : ℕ}

theorem ratetransfer18_result {d : ℕ} (hu : 0 < u) (hd : d ≤ n)
    (hh : h ∈ Icc 0 (log ↑(d+1 : ℕ))) :
    (orbit11Answer false (d+1) (1+u) h = orbit11Answer false (n+1) (1+u) h ∧
      trsupp18Sizes d u h = trsupp18Sizes n u h ∩ Iic (d+1)) ∨
    (orbit11Answer false (n+1) (1+u) h < orbit11Answer false (d+1) (1+u) h ∧
      ∀ k ∈ trsupp18Sizes n u h, d+1 < k) := by
  rcases (orbit11_min_mono (lt_add_of_pos_right _ hu) hh (Nat.succ_le_succ hd)).eq_or_lt with
    he | he
  · exact Or.inl ⟨he.symm,ratetransfer18_eq hu hd he.symm⟩
  exact Or.inr ⟨he,fun _ hk => lt_of_not_ge fun hle =>
    he.ne (ratetransfer18_down hu hd hle hk).2.symm⟩

end Selection
