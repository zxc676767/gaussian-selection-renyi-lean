import Run18OrderScanResult

/-! On each rectangle the scan reads the genuine left and right integrals. The count excludes the prior evaluation of those input costs. -/
noncomputable section
open Real Set Filter
open scoped Topology
namespace Selection

variable {n k l m : ℕ} {α h u d : ℝ}

open MeasureTheory
variable {x y a b c s t : ℝ} {i j r D : ℕ} {E : Set (ℕ × ℕ)}
variable [NeZero n]
variable {p : ℝ × ℝ}

omit [NeZero n] in
theorem orderfinal18_inputs (hx : 0 < x) (hy : y < log n) (hu : u ∈ Icc x y)
    (b : ℝ) (i : ℕ) :
    orderscan18Left n x (u,b) i = (∫ s in Ioo x u, twindeficit18D n i (1+b) s) ∧
    orderscan18Right n y (u,b) i = (∫ s in Ioo u y, twindeficit18D n i (1+b) s) :=
  ⟨orderarea18_eq hx.le (hu.2.trans hy.le) i b,orderarea18_eq (hx.le.trans hu.1) hy.le i b⟩

def OrderFinal18Scan (n D : ℕ) (x y : ℝ) (p : ℝ × ℝ) :=
  let L := orderscan18Left n x p
  let R := orderscan18Right n y p
  let code := orderscan18Code L R D (n-D-2)
  ordermin18F n (orderdrop18E n D) x y p =
    ordersides18P x y p.1 + (code.foldl orderscan18Exec ⟨R 2,0,0⟩).best ∧
  code.length ≤ 3*n ∧
  (code.filter orderscan18Add).length = n-D-1 ∧
  (code.filter (fun u => !orderscan18Add u)).length = 2*(n-D-2)

omit [NeZero n] in
theorem orderfinal18_scan (hn : 2 ≤ n) (hd : D ∈ Finset.Icc 1 (n-2)) :
    ∀ x y p, OrderFinal18Scan n D x y p :=
  orderscan18_result (Finset.mem_Icc.mp hd).1 (Finset.mem_Icc.mp hd).2 hn

end Selection
