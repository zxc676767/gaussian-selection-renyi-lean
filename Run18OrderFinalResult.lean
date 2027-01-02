import Run18OrderFinalScan
import Run18OrderFinalArea
import Run18OrderQuadResult

/-! Theorem 183. A complete all-dimensional integer test for the largest direct decrease over all orders, with literal minima, quadrature, search history and the inner operation count. -/
noncomputable section
open Real Set Filter
open scoped Topology
namespace Selection

variable {n k l m : ℕ} {α h u d : ℝ}

open MeasureTheory
variable {x y a b c s t : ℝ} {i j r D : ℕ} {E : Set (ℕ × ℕ)}
variable [NeZero n]
variable {p : ℝ × ℝ}

theorem theorem183 (hn : 2 ≤ n) :
    (∀ (E : Set (ℕ × ℕ)) (a c : ℝ), 0 < a → a < c →
      (0 < ordermin18Area n E a c ↔ ∃ b ∈ Icc a c, OrderHit18Transition n E b) ∧
      (orderhit18Pairs n E = ∅ → ordermin18Area n E a c = 0) ∧
      ∀ x y : ℝ, x < y →
        orderquad18Test (ordermin18F n E x y) x y a c = min 1 (ordermin18M n E x y a c) ∧
        (orderquad18Test (ordermin18F n E x y) x y a c = 0 ↔ ordermin18M n E x y a c = 0)) ∧
    IsGreatest (orderdrop18S n) (orderdrop18J n) ∧
    (∀ D : ℕ, 0 < D → (0 < orderfinal18A n D ↔ D ≤ orderdrop18J n)) ∧
    orderdrop18J n = (∑ D ∈ Finset.Icc 1 (n-2), if 0 < orderfinal18A n D then 1 else 0) ∧
    ((orderfinal18Query n).1 = orderdrop18J n ∧
      (orderfinal18Query n).2.length ≤ Nat.clog 2 (n-1) ∧
      (orderfinal18Query n).2.Nodup ∧
      ∀ D ∈ (orderfinal18Query n).2, D ∈ Finset.Icc 1 (n-2)) ∧
    (∀ (x y u : ℝ), 0 < x → y < log n → u ∈ Icc x y → ∀ b i,
      orderscan18Left n x (u,b) i = (∫ s in Ioo x u, twindeficit18D n i (1+b) s) ∧
      orderscan18Right n y (u,b) i = (∫ s in Ioo u y, twindeficit18D n i (1+b) s)) ∧
    ∀ D ∈ Finset.Icc 1 (n-2), ∀ x y p, OrderFinal18Scan n D x y p := by
  refine ⟨?_,orderdrop18_greatest n,?_,orderfinal18_sum n,orderfinal18_queries hn,
    fun _ _ _ hx hy hu => orderfinal18_inputs hx hy hu,fun _ hd => orderfinal18_scan hn hd⟩
  · intro E a c ha hc
    exact ⟨ordermin18_result ha hc.le,ordermin18_empty ha hc.le,
      fun _ _ hxy => orderquad18_result ha hc hxy E⟩
  intro D hd
  rw [orderfinal18_eq]
  exact orderdrop18_test hd

end Selection
