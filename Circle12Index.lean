import Circle12Sum
import Mathlib.Tactic.IntervalCases
import Mathlib.Tactic.NormNum

noncomputable section
open Metric Finset
namespace Selection

def circle12Pt (i : ℕ) : ℂ := (i:ℂ)-11
def circle12Idx := Finset.range 23
def circle12Grid : Finset ℂ := circle12Idx.image circle12Pt
def circle12Abs (i j : ℕ) : ℕ := (i-j)+(j-i)
def circle12Rad (i : ℕ) := circle12Abs i 11
def circle12Den (i : ℕ) := ∏ j ∈ circle12Idx.erase i, circle12Abs i j

theorem circle12_inj : Function.Injective circle12Pt := by
  intro i j hij
  unfold circle12Pt at hij
  exact_mod_cast (sub_left_inj.mp hij)

theorem circle12_gap (i j : ℕ) :
    ‖circle12Pt i-circle12Pt j‖ = (circle12Abs i j:ℝ) := by
  have he : circle12Pt i-circle12Pt j = ((i:ℝ)-j:ℝ) := by
    simp [circle12Pt]
  rw [he,Complex.norm_real,Real.norm_eq_abs]
  rcases le_total j i with h|h
  · rw [abs_of_nonneg (sub_nonneg.mpr (by exact_mod_cast h)),circle12Abs,
      Nat.sub_eq_zero_of_le h,add_zero,Nat.cast_sub h]
  · rw [abs_of_nonpos (sub_nonpos.mpr (by exact_mod_cast h)),neg_sub,circle12Abs,
      Nat.sub_eq_zero_of_le h,zero_add,Nat.cast_sub h]

theorem circle12_center : circle12Pt 11 = 0 := by norm_num [circle12Pt]

theorem circle12_norm (i : ℕ) : ‖circle12Pt i‖ = (circle12Rad i:ℝ) := by
  simpa [circle12_center,circle12Rad] using circle12_gap i 11

theorem circle12_abs_le {i : ℕ} (hi : i ∈ circle12Idx) : circle12Rad i ≤ 11 := by
  rw [circle12Idx,mem_range] at hi
  unfold circle12Rad circle12Abs
  omega

theorem circle12_ball (a : ℂ) (ha : a ∈ circle12Grid) : ‖a‖ ≤ 11 := by
  obtain ⟨i,hi,rfl⟩ := mem_image.mp ha
  rw [circle12_norm]
  exact_mod_cast circle12_abs_le hi

theorem circle12_card : circle12Grid.card = 23 := by
  rw [circle12Grid,card_image_of_injective _ circle12_inj,circle12Idx,card_range]

theorem circle12_weight (i : ℕ) :
    ‖Lagrange.nodalWeight circle12Grid id (circle12Pt i)‖ = (circle12Den i:ℝ)⁻¹ := by
  have he : circle12Grid.erase (circle12Pt i) =
      (circle12Idx.erase i).image circle12Pt := by
    ext x
    simp only [mem_erase,circle12Grid,mem_image]
    constructor
    · rintro ⟨hn,j,hj,rfl⟩
      exact ⟨j,⟨fun e => hn (congrArg circle12Pt e),hj⟩,rfl⟩
    · rintro ⟨j,⟨hn,hj⟩,rfl⟩
      exact ⟨fun e => hn (circle12_inj e),j,hj,rfl⟩
  rw [Lagrange.nodalWeight,he,prod_image circle12_inj.injOn,norm_prod,circle12Den,
    Nat.cast_prod,← prod_inv_distrib]
  exact Finset.prod_congr rfl fun j _ => by rw [id_eq,id_eq,norm_inv,circle12_gap]

theorem circle12_den_zero : circle12Den 11 = 1593350922240000 := by decide +kernel

theorem circle12_distinguished {u : ℂ} (hu : ‖u‖ ≤ 1/2) (hn : u ≠ 0) :
    u ∉ circle12Grid := by
  intro h
  obtain ⟨i,hi,rfl⟩ := mem_image.mp h
  rw [circle12_norm] at hu
  have hi' : circle12Rad i < 1 := by exact_mod_cast
    (show (circle12Rad i:ℝ) < 1 by linarith)
  unfold circle12Rad circle12Abs at hi'
  exact hn ((congrArg circle12Pt (show i = 11 by omega)).trans circle12_center)

end Selection
