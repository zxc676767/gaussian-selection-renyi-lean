import Run18MassFloorSum
import Run18MassFloorRows
import Run18MassPhaseTies

/-! The compressed list and its jump test at an arbitrary cut, specialized to Theorem 176 with cut dimension 180. -/
noncomputable section
open Real Set Filter
open scoped Topology
namespace Selection

variable {n k l m : ℕ} {α h u d : ℝ}

open MeasureTheory
variable {r j i : ℕ} {c v : ℝ} {right : Bool}
variable [NeZero n] [NeZero k]

theorem massfloor18_result (ha : 1 < α) (hk : k ≤ n) (hh : h ∈ Ioo 0 (log n)) :
    (∀ j, MassBlock18Win n k α h j ↔ j ∈ Orbit11Supports false n α h) ∧
    (∀ t j, 0 < massfloor18L t n k j α h ↔ j ∈ twinsides18Set t n α h) ∧
    (∀ t, twinsides18Set t n α h = {twinjump18J t n α h}) ∧
    (massphase18T n α).Finite ∧
    (log k < h →
      massfloor18D n k α h = (twinjump18J false n α h:ℤ) - (twinjump18J true n α h:ℤ) ∧
      (0 < massfloor18D n k α h ↔ twinjump18J true n α h < twinjump18J false n α h) ∧
      (massfloor18D n k α h < 0 ↔ twinjump18J false n α h < twinjump18J true n α h)) := by
  refine ⟨fun _ => massblock18_result ha (Ioo_subset_Ioc_self hh) hk,
    massfloor18_read ha hk hh,fun t => (twinjump18_index ha hh t).2.2,massphase18_ties ha,?_⟩
  intro hl
  rw [massfloor18_sum ha hk ⟨hl,hh.2⟩]
  omega

theorem theorem176 {b : ℝ} (hn : 181 ≤ n) (hb : 0 < b) (hh : h ∈ Ioo 0 (log n)) :
    (∀ j c, MassBlock18List n 180 (1+b) h j c ↔
      (⌈exp h⌉₊ ≤ 180 ∧ j ∈ Orbit11Supports false 180 (1+b) h ∧
        c = orbit11Answer false 180 (1+b) h) ∨
      (max ⌈exp h⌉₊ 181 ≤ j ∧ j ≤ n ∧
        (c = masslist18C true (j-1) (1+b) h ∨
          (j = ⌈exp h⌉₊ ∧ c = masslist18C false (j-1) (1+b) h)))) ∧
    (∀ j, MassBlock18Win n 180 (1+b) h j ↔ j ∈ Orbit11Supports false n (1+b) h) ∧
    (∀ t j, 0 < massfloor18L t n 180 j (1+b) h ↔ j ∈ twinsides18Set t n (1+b) h) ∧
    (∀ t, twinsides18Set t n (1+b) h = {twinjump18J t n (1+b) h}) ∧
    (massphase18T n (1+b)).Finite ∧
    (log (180:ℝ) < h →
      massfloor18D n 180 (1+b) h = (twinjump18J false n (1+b) h:ℤ) -
        (twinjump18J true n (1+b) h:ℤ) ∧
      (0 < massfloor18D n 180 (1+b) h ↔ twinjump18J true n (1+b) h < twinjump18J false n (1+b) h) ∧
      (massfloor18D n 180 (1+b) h < 0 ↔ twinjump18J false n (1+b) h < twinjump18J true n (1+b) h)) := by
  refine ⟨fun _ _ => massfloor18_rows (k:=180) hh.1,?_⟩
  simpa only [Nat.cast_ofNat] using
    (massfloor18_result (lt_add_of_pos_right 1 hb) (show 180 ≤ n by omega) hh)

end Selection
