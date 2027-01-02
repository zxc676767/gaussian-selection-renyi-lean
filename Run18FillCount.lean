import Run18FillCard

/-! A closed formula for the number and value of the limiting minima. -/
noncomputable section
open Real Set Filter
open scoped Topology
namespace Selection


variable {d r : ℕ} {p q : Fin d → ℝ} {m : ℝ} {s : Finset (Fin d)}

theorem fill18_finite (d : ℕ) (m : ℝ) (r : ℕ) :
    (fill18Family d m r).Finite :=
  (Set.toFinite {s : Finset (Fin d) | s.card = r}).image _

theorem fill18_card [NeZero d] (hm : 0 < m) :
    (fill18Minima d m).ncard = d.choose (rung18Index d m) +
      if rung18Index d m < d ∧ m = rung18Next (rung18Index d m) then
        d.choose (rung18Index d m+1) else 0 := by
  classical
  rw [fill18_explicit hm]
  by_cases ht : rung18Index d m < d ∧ m = rung18Next (rung18Index d m)
  · rw [if_pos ht]
    have he : {p ∈ fill18Family d m (rung18Index d m+1) |
        rung18Index d m < d ∧ m = rung18Next (rung18Index d m)} =
        fill18Family d m (rung18Index d m+1) := by
      ext p
      exact ⟨fun h => h.1,fun h => ⟨h,ht⟩⟩
    rw [he]
    rw [ncard_union_eq (fill18_disjoint hm _) (fill18_finite _ _ _) (fill18_finite _ _ _),
      fill18_count hm,fill18_count hm]
  simp [ht,fill18_count hm]

theorem fill18_value_exact [NeZero d] (hm : 0 < m) :
    IsLeast (shiftpair18Cost '' shiftpair18Set d m)
      (m*(rung18P m (rung18Index d m)+1)) := by
  have hh := rung18_first (Nat.pos_of_ne_zero (NeZero.ne d)) hm
  obtain ⟨s,hs⟩ := fill18_labels hh.1.2
  have hw : Rung18Win d m s.card := by rwa [hs]
  obtain ⟨hp,ho⟩ := fill18_sufficient hm hw
  have he := fill18_value m (show 0 < s.card from hw.1.1)
  rw [hs] at he
  refine ⟨⟨_,hp,he⟩,?_⟩
  rintro _ ⟨q,hq,rfl⟩
  exact he.symm.trans_le (isMinOn_iff.mp ho q hq)

end Selection
