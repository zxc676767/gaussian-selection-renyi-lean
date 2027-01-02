import Run18OrderMinResult
import Run18OrderBisResult

/-! The sum and bisection formulas use the literal triple integral over the nested minima. This transports both the value and every query in the history. -/
noncomputable section
open Real Set Filter
open scoped Topology
namespace Selection

variable {n k l m : ℕ} {α h u d : ℝ}

open MeasureTheory
variable {x y a b c s t : ℝ} {i j r D : ℕ} {E : Set (ℕ × ℕ)}
variable [NeZero n]
variable {p : ℝ × ℝ}

def orderfinal18A (n D : ℕ) :=
  ∫ a in Ioo 0 orderdrop18B, ordermin18Area n (orderdrop18E n D) a orderdrop18B

def orderfinal18Query (n : ℕ) := orderbis18Run
  (fun D => 0 < orderfinal18A n D) (n-2) (Nat.clog 2 (n-1)) 0

theorem orderfinal18_eq (n : ℕ) [NeZero n] : orderfinal18A n = orderdrop18Area n :=
  funext fun _ => ordermin18_all orderdrop18B _

theorem orderfinal18_sum (n : ℕ) [NeZero n] :
    orderdrop18J n = ∑ D ∈ Finset.Icc 1 (n-2), if 0 < orderfinal18A n D then 1 else 0 := by
  rw [orderfinal18_eq]
  exact orderdrop18_result n

theorem orderfinal18_queries (hn : 2 ≤ n) :
    (orderfinal18Query n).1 = orderdrop18J n ∧
    (orderfinal18Query n).2.length ≤ Nat.clog 2 (n-1) ∧
    (orderfinal18Query n).2.Nodup ∧
    ∀ D ∈ (orderfinal18Query n).2, D ∈ Finset.Icc 1 (n-2) := by
  unfold orderfinal18Query
  rw [orderfinal18_eq]
  exact orderbis18_result hn

end Selection
