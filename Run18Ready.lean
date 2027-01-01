import Run18Unified

/-! Least depths and exact counts for the total solver, including depth zero. -/
noncomputable section
open Real Set
namespace Selection

variable {n : ℕ} [NeZero n] {d : ℕ} {a h : ℝ}

theorem run18_core_pos (ha : 1 < a) (hh : h ∈ Ioo 0 (log n))
    (hd : Run18Ready n a h d) : 0 < d := by
  obtain ⟨p,hp⟩ := orbit12_achieved (n := n) true ha (Ioo_subset_Icc_self hh)
  have hm := ((run18_interior_ready hh).mp hd p).mpr hp
  have ht := Finset.card_pos.mpr (show (upper17Roster n a h d).Nonempty from ⟨p,hm⟩)
  have hz := ht.trans_le (upper17_card n a h d)
  by_contra! h
  rw [Nat.eq_zero_of_le_zero h,mul_zero,zero_mul] at hz
  exact lt_irrefl _ hz

theorem run18_least_all (ha : 1 < a) :
    IsLeast {d | Run18Ready n a h d} (run18DepthAll n a h) ∧
    IsLeast {d | ∀ j ≥ d, Run18Ready n a h j} (run18Permanent n a h) := by
  obtain ⟨hr,hs⟩ := run18_all_ready (n := n) (h := h) ha
  refine ⟨⟨hr,?_⟩,⟨hs,?_⟩⟩
  · intro d hd
    unfold run18DepthAll
    split_ifs with hh
    · exact (run18_least ha hh).1.2
        (show d ∈ {d | 0 < d ∧ Upper17Complete n a h d} from
          ⟨run18_core_pos ha hh hd,(run18_interior_ready hh).mp hd⟩)
    exact Nat.zero_le _
  intro d hd
  change ∀ j ≥ d, Run18Ready n a h j at hd
  unfold run18Permanent
  split_ifs with hh
  · exact (run18_least ha hh).2.2
      (show d ∈ {d | 0 < d ∧ ∀ j ≥ d, Upper17Complete n a h j} from
        ⟨run18_core_pos ha hh (hd d le_rfl),fun j hj => (run18_interior_ready hh).mp (hd j hj)⟩)
  exact Nat.zero_le _

theorem run18_all_card (ha : 1 < a) (hd : Run18Ready n a h d) :
    (run18Solver n a h d).card = run18Number n a h := by
  rw [←run18_number (n := n) (h := h) ha,←show
    (↑(run18Solver n a h d) : Set (Fin n → ℝ)) =
      {p : Fin n → ℝ | Orbit11Opt true a h p} from hd,Set.ncard_coe_Finset]

end Selection

