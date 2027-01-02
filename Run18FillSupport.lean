import Run18FillPad
import Run18ShiftPairFace

/-! A minimizing vector is constant on its positive support. -/
noncomputable section
open Real Set Filter
open scoped Topology
namespace Selection


variable {d r : ℕ} {p q : Fin d → ℝ} {m : ℝ} {s : Finset (Fin d)}

theorem fill18_mass (hm : 0 < m) (hp : p ∈ shiftpair18Set d m) :
    0 < (positiveSupport p).card := by
  by_contra! hc
  have hz := Finset.card_eq_zero.mp (Nat.eq_zero_of_le_zero hc)
  have hh (i : Fin d) : p i = 0 := by
    by_contra hi
    have he := mem_positiveSupport.mpr ((hp.1 i).lt_of_ne (Ne.symm hi))
    simp [hz] at he
  exact hm.ne' (by rw [← hp.2]; simp [hh])

theorem fill18_uniform (hm : 0 < m) (hp : p ∈ shiftpair18Set d m)
    (ho : IsMinOn shiftpair18Cost (shiftpair18Set d m) p) :
    p = fill18Pad m (positiveSupport p) := by
  have hs := fill18_mass hm hp
  obtain ⟨i,hi⟩ := Finset.card_pos.mp hs
  have he : p = fun k => if k ∈ positiveSupport p then p i else 0 := by
    funext k
    split_ifs with h
    · exact shiftpair18_uniform hp ho (mem_positiveSupport.mp h) (mem_positiveSupport.mp hi)
    exact le_antisymm (le_of_not_gt fun h' => h (mem_positiveSupport.mpr h')) (hp.1 k)
  have ht : (positiveSupport p).card*p i = m := by
    calc
      _ = ∑ k, if k ∈ positiveSupport p then p i else 0 :=
        (fill18_sum _ _ (fun x => x) rfl).symm
      _ = ∑ k, p k := congrArg (fun q : Fin d → ℝ => ∑ k, q k) he.symm
      _ = m := hp.2
  have hl := (eq_div_iff (Nat.cast_pos.mpr hs).ne').mpr ((mul_comm _ _).trans ht)
  exact he.trans (by rw [hl]; rfl)

end Selection
