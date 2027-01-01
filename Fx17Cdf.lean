import Fx17Fraction
import Fx17Point
import Fx17Eight

noncomputable section
namespace Selection

def fx17Phi (x : ℤ) := (fx17P x (fx17Calc 2 x):ℝ)/fx17Z
def fx17Pdf (x : ℤ) := (fx17N (fx17Calc 0 x):ℝ)/fx17E

theorem fx17_c_small : |rat17Const| ≤ 1 := by
  rw [abs_le]
  norm_num [rat17Const]

theorem fx17_phi {x : ℤ} (hx : |fx17Arg x| ≤ 20) (hv : 0 < fx17Calc 2 x) :
    |rat17Cdf (fx17Arg x) - fx17Phi x| ≤ 1/10^75 := by
  have ha := fx17_p_series hx hv
  rw [abs_sub_comm] at ha
  rw [fx17Phi,fx17_p_raw,fx17_f_raw,←fx17Arg,←fx17Raw,←fx17Out,rat17Cdf,
    add_sub_add_left_eq_sub,←mul_sub,←mul_sub,abs_mul,abs_mul]
  exact (mul_le_mul hx (mul_le_mul fx17_c_small ha (abs_nonneg _) (by norm_num))
    (by positivity) (by norm_num)).trans (by norm_num)

theorem fx17_pdf {x : ℤ} (hx : |fx17Arg x| ≤ 20) (hu : 0 < fx17Calc 0 x) :
    |rat17Pdf (fx17Arg x) - fx17Pdf x| ≤ 1/10^75 := by
  have ha := fx17_f_series hx hu
  rw [abs_sub_comm] at ha
  rw [fx17Pdf,fx17_f_raw,←fx17Raw,←fx17Out,rat17Pdf,←mul_sub,abs_mul]
  exact (mul_le_mul fx17_c_small ha (abs_nonneg _) (by norm_num)).trans (by norm_num)

theorem fx17_sample {j i w : ℕ} (hj : j < 2592) (hi : i < 64)
    (h : fx17Test j i w = true) :
    w ≤ 10^36 ∧ Rat17Close (rat17P (fold17Q j i)) w := by
  simp only [fx17Test,Bool.and_eq_true,decide_eq_true_eq] at h
  refine ⟨h.1.1,fx17_cert h.2 ?_⟩
  rw [rat17_cast_p,←fx17_point]
  exact (fx17_phi (fx17_size hj hi) h.1.2).trans (by norm_num)

def Fx17Tables (a : ℕ → List ℕ) : Prop :=
  ∀ j < 2592, j%4 ≠ 0 → fx17Row j (a j) = true

def fx17Read (a : ℕ → List ℕ) (j i : ℕ) := (a j).getD i 0

theorem fx17_table {a : ℕ → List ℕ} (h : Fx17Tables a) : Fold17Table (fx17Read a) := by
  intro j hj hm i hi
  have hs := h j hj hm
  simp only [fx17Row,fx17Block,List.all_eq_true,List.mem_range] at hs
  have hv := hs (i/8) (by omega) (i%8) (by omega)
  rw [Nat.div_add_mod] at hv
  exact fx17_sample hj hi hv

end Selection
