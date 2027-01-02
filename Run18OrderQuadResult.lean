import Run18OrderQuadThreshold
import Run18OrderQuadFubini
import Run18OrderMinResult

/-! A completely iterated real quadrature equals the actual nested minimum clipped at one, and detects its zeros on each nondegenerate rectangle. -/
noncomputable section
open Real Set Filter
open scoped Topology
namespace Selection

variable {n k l m : ℕ} {α h u d : ℝ}

open MeasureTheory
variable {x y a b c s t : ℝ} {i j r : ℕ} {E : Set (ℕ × ℕ)}
variable {p : ℝ × ℝ} {F : ℝ × ℝ → ℝ}
open scoped Classical

def orderquad18Test (F : ℝ × ℝ → ℝ) (x y a c : ℝ) :=
  ∫ t in Ioc (0:ℝ) 1, if
    (∫ u in Icc x y, ∫ b in Icc a c, if F (u,b) < t then (1:ℝ) else 0) = 0
    then (1:ℝ) else 0

theorem orderquad18_test (hf : ContinuousOn F (orderquad18D x y a c)) :
    orderquad18Test F x y a c = orderquad18T F x y a c := by
  unfold orderquad18Test orderquad18T
  simp_rw [orderquad18_fubini hf]

variable [NeZero n]

theorem orderquad18_result (ha : 0 < a) (hac : a < c) (hxy : x < y) (E : Set (ℕ × ℕ)) :
    orderquad18Test (ordermin18F n E x y) x y a c = min 1 (ordermin18M n E x y a c) ∧
      (orderquad18Test (ordermin18F n E x y) x y a c = 0 ↔ ordermin18M n E x y a c = 0) := by
  have hf : ContinuousOn (ordermin18F n E x y) (orderquad18D x y a c) :=
    ordermin18_cont ha E
  have hn : ∀ p ∈ orderquad18D x y a c, 0 ≤ ordermin18F n E x y p :=
    fun p hp => ordermin18_nonneg (p:=p) (ha.trans_le hp.2.1) E x y
  rw [orderquad18_test hf]
  exact ⟨orderquad18_threshold hxy hac hf hn,orderquad18_zero hxy hac hf hn⟩

end Selection
