import Run18TwinWeightPiece

/-! Disjoint intervals select exactly one term after the first actual change and no terms beforehand. -/
noncomputable section
open Real Set Filter
open scoped Topology
namespace Selection

variable {n k l m : ℕ} {α h u d : ℝ}

open MeasureTheory
variable {x y a b : ℝ} {i j r : ℕ} {s : Set ℝ}
variable {right : Bool} [NeZero n]
variable {g : ℝ → ℕ → ℕ → ℝ}

theorem twinweight18_disjoint (ha : 1 < α) (hu : u ∈ twinjump18E n α) (g : ℝ → ℕ → ℕ → ℝ)
    (hne : u ≠ twingap18U n α h) : twinweight18Piece n α g u h = 0 := by
  apply indicator_of_not_mem
  intro ht
  exact hne (twingap18_result ha (twingap18_next ha (Or.inr hu) hu.1.2) ht).symm

theorem twinweight18_result (ha : 1 < α) (H : TwinGap18 n α a (twingap18V n α a))
    (hh : h ∈ Ioo a (twingap18V n α a)) (g : ℝ → ℕ → ℕ → ℝ) :
    (∑ u ∈ (twinjump18_finite (n:=n) ha).toFinset, twinweight18Piece n α g u h) =
      if 0 < a then g a (twinjump18J false n α a) (twinjump18J true n α a) /
        (twingap18V n α a-a) else 0 := by
  have hv := twingap18_result ha H hh
  split
  next hp =>
    have hu := H.left.resolve_left hp.ne'
    have hm := (twinjump18_finite (n:=n) ha).mem_toFinset.mpr hu
    rw [Finset.sum_eq_single_of_mem a hm,twinweight18Piece,indicator_of_mem hh]
    intro u ht hn
    exact twinweight18_disjoint ha ((twinjump18_finite (n:=n) ha).mem_toFinset.mp ht) g (by rwa [hv])
  next hp =>
    apply Finset.sum_eq_zero
    intro u ht
    have hu : u ∈ twinjump18E n α := (twinjump18_finite (n:=n) ha).mem_toFinset.mp ht
    exact twinweight18_disjoint ha hu g (by rw [hv]; exact ne_of_gt ((le_of_not_gt hp).trans_lt hu.1.1))

theorem twinweight18_outside (ha : 1 < α) (hh : h ∉ Ioo 0 (log n)) (g : ℝ → ℕ → ℕ → ℝ) :
    (∑ u ∈ (twinjump18_finite (n:=n) ha).toFinset, twinweight18Piece n α g u h) = 0 := by
  apply Finset.sum_eq_zero
  intro u ht
  have hu : u ∈ twinjump18E n α := (twinjump18_finite (n:=n) ha).mem_toFinset.mp ht
  apply indicator_of_not_mem
  exact fun h' => hh ((twingap18_next ha (Or.inr hu) hu.1.2).inside h').1

end Selection
