import Run18OrderDropSize
import Run18OrderAggregateResult

/-! All dimensions, all orders. A threshold test for the maximum drop, its indicator sum, and a certificate for any proposed answer. -/
noncomputable section
open Real Set Filter
open scoped Topology
namespace Selection

variable {n k l m : ℕ} {α h u d : ℝ}

open MeasureTheory
variable {x y a b c s t : ℝ} {i j r D : ℕ} {E : Set (ℕ × ℕ)}
variable [NeZero n]

def orderdrop18Area (n D : ℕ) :=
  orderagg18Triple n (orderdrop18E n D) orderdrop18B

theorem orderdrop18_test (hd : 0 < D) : 0 < orderdrop18Area n D ↔ D ≤ orderdrop18J n := by
  rw [orderdrop18Area,orderagg18_result,orderdrop18_witness hd]

theorem orderdrop18_certify (r : ℕ) :
    orderdrop18J n = r ↔
      (r = 0 ∨ 0 < orderdrop18Area n r) ∧ ¬ 0 < orderdrop18Area n (r+1) := by
  rw [orderdrop18_test (Nat.succ_pos r)]
  rcases Nat.eq_zero_or_pos r with h|h
  · simp [h,Nat.lt_one_iff]
  rw [orderdrop18_test h]
  omega

theorem orderdrop18_result (n : ℕ) [NeZero n] :
    orderdrop18J n = ∑ D ∈ Finset.Icc 1 (n-2), if 0 < orderdrop18Area n D then 1 else 0 := by
  have hb := orderdrop18_bound (orderdrop18_greatest n).1
  have he : (Finset.Icc 1 (n-2)).filter (fun D => 0 < orderdrop18Area n D) =
      Finset.Icc 1 (orderdrop18J n) := by
    ext D
    simp only [Finset.mem_filter,Finset.mem_Icc]
    constructor
    · rintro ⟨⟨hd,_⟩,ht⟩
      exact ⟨hd,(orderdrop18_test hd).mp ht⟩
    rintro ⟨hd,ht⟩
    exact ⟨⟨hd,ht.trans hb⟩,(orderdrop18_test hd).mpr ht⟩
  rw [Finset.sum_boole,he,Nat.card_Icc,Nat.cast_id]
  omega

end Selection
