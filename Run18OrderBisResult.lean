import Run18OrderBisLocate
import Run18OrderDropResult

/-! The actual sequence of area tests, including the dimension-two case, stays within the allowed thresholds and never repeats a query. -/
noncomputable section
open Real Set Filter
open scoped Topology
namespace Selection

variable {n k l m : ℕ} {α h u d : ℝ}

open MeasureTheory
variable {x y a b c s t : ℝ} {i j r D : ℕ} {E : Set (ℕ × ℕ)}
variable [NeZero n]

def orderbis18Query (n : ℕ) := orderbis18Run
  (fun D => 0 < orderdrop18Area n D) (n-2) (Nat.clog 2 (n-1)) 0

theorem orderbis18_result (hn : 2 ≤ n) :
    (orderbis18Query n).1 = orderdrop18J n ∧
    (orderbis18Query n).2.length ≤ Nat.clog 2 (n-1) ∧
    (orderbis18Query n).2.Nodup ∧
    ∀ D ∈ (orderbis18Query n).2, D ∈ Finset.Icc 1 (n-2) := by
  have hb := orderdrop18_bound (orderdrop18_greatest n).1
  have hu : n-1 ≤ 2 ^ Nat.clog 2 (n-1) := (Nat.le_pow_iff_clog_le Nat.one_lt_two).mpr le_rfl
  obtain ⟨hl,hd,ht⟩ := orderbis18_trace (fun D => 0 < orderdrop18Area n D)
    (n-2) (Nat.clog 2 (n-1)) 0
  refine ⟨?_,hl,hd,fun D hD => Finset.mem_Icc.mpr ⟨(ht D hD).1,(ht D hD).2.2⟩⟩
  unfold orderbis18Query
  apply orderbis18_locate (fun _ h => orderdrop18_test h) hb (Nat.zero_le _)
  omega

end Selection
