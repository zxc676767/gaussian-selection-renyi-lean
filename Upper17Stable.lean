import Upper17First

noncomputable section
open Set Real
namespace Selection
set_option maxHeartbeats 1100000

variable {n : ℕ} [NeZero n] {α h : ℝ}

/-- The first layer after which every layer is exact is one plus
the largest failing positive index, with empty supremum zero. -/
theorem upper17_stable (ha : 1 < α) (hh : h ∈ Ioo 0 (log n)) :
    IsLeast {d : ℕ | 0 < d ∧ ∀ j ≥ d, Upper17Complete n α h j}
      (upper17Stable n α h) := by
  refine ⟨⟨Nat.succ_pos _,?_⟩,?_⟩
  · intro j hj
    by_contra hbad
    have hp : 0 < j := lt_of_lt_of_le (Nat.succ_pos _) hj
    have hm := (upper17_bad_layer ha hh).mpr ⟨hp,hbad⟩
    have hle : j ≤ (upper17Misses n α h).sup id := Finset.le_sup (f := id) hm
    unfold upper17Stable at hj
    omega
  rintro d ⟨hd,hc⟩
  have hle : (upper17Misses n α h).sup id ≤ d-1 := by
    apply Finset.sup_le
    intro j hj
    have hn : ¬d ≤ j := fun h => ((upper17_bad_layer ha hh).mp hj).2 (hc j h)
    change j ≤ d-1
    omega
  unfold upper17Stable
  omega

theorem upper17_stops (ha : 1 < α) (hh : h ∈ Ioo 0 (log n)) :
    0 < upper17First n α h ∧ upper17First n α h ≤ upper17Stable n α h ∧
      upper17Stable n α h ≤ (upper17Layer n α h+1)/2 := by
  have h₁ := upper17_first_exact ha hh
  have h₂ := upper17_stable ha hh
  refine ⟨h₁.1.1,h₁.2 ⟨h₂.1.1,h₂.1.2 _ le_rfl⟩,?_⟩
  rw [←upper17_half_layer ha hh]
  exact h₂.2 ⟨upper17_cut_pos ha hh,fun _ hj => upper17_complete_after ha hh hj⟩

/-- A bound on all maximizing laws, including distinct permutations.
A single representative roster suffices before applying permutations. -/
theorem upper17_first_list (ha : 1 < α) (hh : h ∈ Ioo 0 (log n)) :
    let d := upper17First n α h
    (upper17Net n α h d).card ≤ (⌈exp h⌉₊-1)*2*d ∧
    (upper17Roster n α h d).card ≤ (⌈exp h⌉₊-1)*2*d*n.factorial ∧
    ∀ p : Fin n → ℝ, Orbit11Opt true α h p ↔
      ∃ q ∈ upper17Net n α h d, ∃ σ : Equiv.Perm (Fin n), p = q ∘ σ := by
  refine ⟨upper17_net_size _ _ _ _,upper17_card _ _ _ _,fun p => ?_⟩
  exact (((upper17_first_exact ha hh).1.2 p).symm.trans upper17_roster_mem)

end Selection
