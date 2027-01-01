import Upper17Final

noncomputable section
open Set Real
namespace Selection

/-! A disjoint mesh. A winning left endpoint is used before the open
cell test. The endpoint u = 0 is never an admissible angle. -/

def upper17L (d j : ℕ) := (j:ℝ)/d
def upper17R (d j : ℕ) := ((j:ℝ)+1)/d
def Upper17Edge (n k l : ℕ) (α h : ℝ) (d j : ℕ) : Prop :=
  0 < upper17L d j ∧
  orbit11Track k l (n-(k+l)) α h (upper17L d j) = fill15Upper n α h

def Upper17Occupied (n k l : ℕ) (α h : ℝ) (d j : ℕ) : Prop :=
  Upper17Edge n k l α h d j ∨
  0 < orbit11Depth true n k l (n-(k+l)) α h (upper17L d j) (upper17R d j)

open Classical in
def upper17Pick (n k l : ℕ) (α h : ℝ) (d j : ℕ) :=
  if Upper17Edge n k l α h d j then upper17L d j
  else orbit11Angle true n k l (n-(k+l)) α h (upper17L d j) (upper17R d j)

variable {d j : ℕ} {u v : ℝ}

theorem upper17_bin_bounds (hj : j < d) :
    0 ≤ upper17L d j ∧ upper17L d j < upper17R d j ∧ upper17R d j ≤ 1 := by
  have hp : (0:ℝ) < d := Nat.cast_pos.mpr (by omega)
  unfold upper17L upper17R
  refine ⟨by positivity,(div_lt_div_iff_of_pos_right hp).mpr (by linarith),?_⟩
  rw [div_le_iff₀ hp,one_mul]
  exact_mod_cast hj

theorem upper17_bin_cover (hd : 0 < d) (hu : u ∈ Ioo (0:ℝ) 1) :
    ∃ j < d, u ∈ Ico (upper17L d j) (upper17R d j) := by
  have hp := (Nat.cast_pos.mpr hd : (0:ℝ) < d)
  have he := mul_lt_mul_of_pos_right hu.2 hp
  rw [one_mul] at he
  have ht : (⌊u*d⌋₊:ℝ) ≤ u*d := Nat.floor_le (mul_nonneg hu.1.le hp.le)
  exact ⟨⌊u*d⌋₊,by exact_mod_cast ht.trans_lt he,
    (div_le_iff₀ hp).mpr ht,(lt_div_iff₀ hp).mpr (Nat.lt_floor_add_one _)⟩

theorem upper17_bin_dist (hu : u ∈ Ico (upper17L d j) (upper17R d j))
    (hv : v ∈ Ico (upper17L d j) (upper17R d j)) : dist u v < 1/(d:ℝ) := by
  have he : upper17R d j = upper17L d j + 1/(d:ℝ) := by
    rw [upper17R,upper17L,add_div]
  rw [Real.dist_eq,abs_lt]
  constructor <;> linarith only [he,hu.1,hu.2,hv.1,hv.2]

end Selection
