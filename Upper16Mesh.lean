import Fill15Top

noncomputable section
open Real Set
namespace Selection

/-- Overlap keeps winners on the internal mesh boundaries. -/
def upper16Left (d j : ℕ) : ℝ := max 0 (((j:ℝ)-1)/d)
def upper16Right (d j : ℕ) : ℝ := ((j:ℝ)+1)/d

variable {n k l d j : ℕ} {α h u v : ℝ}

theorem upper16_bounds (hj : j < d) :
    0 ≤ upper16Left d j ∧ upper16Right d j ≤ 1 := by
  have hd : (0:ℝ) < d := by exact_mod_cast (show 0 < d by omega)
  refine ⟨le_max_left _ _,(div_le_iff₀ hd).mpr ?_⟩
  rw [one_mul]
  exact_mod_cast hj

theorem upper16_cover (hd : 0 < d) (hu : u ∈ Ioo (0:ℝ) 1) :
    ∃ j < d, u ∈ Ioo (upper16Left d j) (upper16Right d j) := by
  have hD : (0:ℝ) < d := by exact_mod_cast hd
  have hu' := mul_lt_mul_of_pos_right hu.2 hD
  rw [one_mul] at hu'
  have hj : (⌊u*d⌋₊:ℝ) ≤ u*d := Nat.floor_le (mul_nonneg hu.1.le hD.le)
  refine ⟨⌊u*d⌋₊,by exact_mod_cast hj.trans_lt hu',max_lt hu.1 ?_,?_⟩
  · exact (div_lt_iff₀ hD).mpr (by linarith only [hj])
  exact (lt_div_iff₀ hD).mpr (Nat.lt_floor_add_one _)

theorem upper16_diameter (hj : j < d)
    (hu : u ∈ Ioo (upper16Left d j) (upper16Right d j))
    (hv : v ∈ Ioo (upper16Left d j) (upper16Right d j)) :
    dist u v < 2/(d:ℝ) := by
  have hD : (0:ℝ) < d := by exact_mod_cast (show 0 < d by omega)
  have hL := (div_lt_iff₀ hD).mp (lt_of_le_of_lt (le_max_right _ _) hu.1)
  have hR := (lt_div_iff₀ hD).mp hv.2
  have hL' := (div_lt_iff₀ hD).mp (lt_of_le_of_lt (le_max_right _ _) hv.1)
  have hR' := (lt_div_iff₀ hD).mp hu.2
  rw [Real.dist_eq,abs_lt,←neg_div,div_lt_iff₀ hD,lt_div_iff₀ hD]
  constructor <;> linarith only [hL,hR,hL',hR']

/-- The threshold is the explicit layer integral on the pruned rows. -/
def upper16Error (n k l : ℕ) (α h u : ℝ) :=
  orbit11Track k l (n-(k+l)) α h u - fill15Upper n α h

def upper16Depth (n k l : ℕ) (α h : ℝ) (d j : ℕ) :=
  orbit11Trim (upper16Error n k l α h) (upper16Left d j) (upper16Right d j)

open Classical in
def upper16Pick (n k l : ℕ) (α h : ℝ) (d j : ℕ) :=
  let r := upper16Depth n k l α h d j
  if upper16Error n k l α h (upper16Left d j+r) = 0
  then upper16Left d j+r else upper16Right d j-r

def upper16Cells (n : ℕ) (α h : ℝ) (d : ℕ) :=
  ((fill15UpperRows n h) ×ˢ Finset.range d).filter
    fun t => 0 < upper16Depth n t.1.1 t.1.2 α h d t.2

theorem upper16_card (n : ℕ) (α h : ℝ) (d : ℕ) :
    (upper16Cells n α h d).card ≤ (⌈exp h⌉₊-1)*2*d := by
  unfold upper16Cells
  apply (Finset.card_filter_le _ _).trans
  rw [Finset.card_product,Finset.card_range]
  exact Nat.mul_le_mul_right _ (fill15_upper_count n h)

theorem upper16_mem :
    ((k,l),j) ∈ upper16Cells n α h d ↔
      (k,l) ∈ fill15UpperRows n h ∧ j < d ∧ 0 < upper16Depth n k l α h d j := by
  simp only [upper16Cells,Finset.mem_filter,Finset.mem_product,Finset.mem_range,and_assoc]

end Selection