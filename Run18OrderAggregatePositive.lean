import Run18OrderAggregateArea

/-! An order at the right endpoint suffices. The entire interval below any witnessing increment has positive area tests. -/
noncomputable section
open Real Set Filter
open scoped Topology
namespace Selection

variable {n k l m : ℕ} {α h u d : ℝ}

open MeasureTheory
variable {x y a b c s t : ℝ} {i j r : ℕ} {E : Set (ℕ × ℕ)}
variable [NeZero n]

theorem orderagg18_positive (c : ℝ) :
    0 < orderagg18A n E c ↔ ∃ b ∈ Ioc 0 c, OrderHit18Transition n E b := by
  have hn : 0 ≤ fun q => orderhit18A n E q c := fun q => orderagg18_nonneg n E q c
  have hi := orderagg18_integrable n E c
  have hp : 0 ≤ orderagg18A n E c := integral_nonneg hn
  have ht : 0 < orderagg18A n E c ↔ orderagg18A n E c ≠ 0 :=
    ⟨fun h => h.ne',fun h => lt_of_le_of_ne hp (Ne.symm h)⟩
  rw [ht,orderagg18A,ne_eq,integral_eq_zero_iff_of_nonneg hn hi]
  constructor
  · intro h
    by_contra he
    apply h
    filter_upwards [ae_restrict_mem measurableSet_Ioo] with q hq
    change orderhit18A n E q c = 0
    refine le_antisymm ?_ (hn q)
    by_contra! h
    obtain ⟨b,hb,hb'⟩ := (orderhit18_positive hq.1).mp h
    exact he ⟨b,⟨hq.1.trans_le hb.1,hb.2⟩,hb'⟩
  rintro ⟨b,hb,he⟩ hz
  obtain ⟨q,hq,hv⟩ := ordersides18_pick hb.1 le_rfl hb.2 hz
  exact ((orderhit18_positive (n:=n) (c:=c) (E:=E) hq.1).mpr
    ⟨b,⟨hq.2.le,hb.2⟩,he⟩).ne' hv

end Selection
