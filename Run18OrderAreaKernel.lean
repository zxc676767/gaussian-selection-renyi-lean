import Run18TwinDeficitResult

/-! A moving-interval deficit integral on a fixed finite entropy domain. The integrand is bounded by one. -/
noncomputable section
open Real Set Filter
open scoped Topology
namespace Selection

variable {n k l m : ℕ} {α h u d : ℝ}

open MeasureTheory
variable {x y a b : ℝ} {i j : ℕ} {f : ℝ → ℝ}
variable {s t u' v : ℝ} {ι : Type*} {F : Filter ι} {B X Y : ι → ℝ}

def orderarea18K (n i : ℕ) (b x y : ℝ) :=
  (Ioo x y).indicator (twindeficit18D n i (1+b))

def orderarea18I (n i : ℕ) (b x y : ℝ) :=
  ∫ s in Ioo 0 (log n), orderarea18K n i b x y s

theorem orderarea18_eq (hx : 0 ≤ x) (hy : y ≤ log n) (i : ℕ) (b : ℝ) :
    orderarea18I n i b x y = ∫ s in Ioo x y, twindeficit18D n i (1+b) s := by
  rw [orderarea18I,orderarea18K,setIntegral_indicator measurableSet_Ioo,
    inter_eq_self_of_subset_right (Ioo_subset_Ioo hx hy)]

variable [NeZero n]

theorem orderarea18_meas (hb : 0 < b) (i : ℕ) (x y : ℝ) :
    Measurable (orderarea18K n i b x y) :=
  (twindeficit18_result (n:=n) (lt_add_of_pos_right 1 hb) i).indicator measurableSet_Ioo

theorem orderarea18_bounds (hb : 0 < b) (i : ℕ) (x y s : ℝ) :
    orderarea18K n i b x y s ∈ Icc (0:ℝ) 1 := by
  rw [orderarea18K]
  by_cases h : s ∈ Ioo x y
  · rw [indicator_of_mem h]
    exact twindeficit18_bounds (lt_add_of_pos_right 1 hb) i s
  rw [indicator_of_not_mem h]
  exact ⟨le_rfl,zero_le_one⟩

end Selection
