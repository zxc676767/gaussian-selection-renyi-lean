import Fx17Nat
import Rat17Cast

noncomputable section
namespace Selection

theorem fx17_fraction {z d : ℤ} {w : ℕ} (ht : fx17Close z d w = true) :
    0 < (d:ℝ) ∧ |(z:ℝ)/d-dot17Factor w| ≤ 3/(5*10^36) := by
  simp only [fx17Close,decide_eq_true_eq] at ht
  have hd : (0:ℝ) < d := by exact_mod_cast ht.1
  have hl : -(3*(d:ℝ)) ≤ 5*((z:ℝ)*10^36-(w:ℝ)*d) := by exact_mod_cast ht.2.1
  have hu : 5*((z:ℝ)*10^36-(w:ℝ)*d) ≤ 3*(d:ℝ) := by exact_mod_cast ht.2.2
  refine ⟨hd,?_⟩
  rw [dot17Factor,abs_le]
  constructor
  · rw [le_sub_iff_add_le,le_div_iff₀ hd]
    linarith only [hl]
  rw [sub_le_iff_le_add,div_le_iff₀ hd]
  linarith only [hu]

theorem fx17_cert {z d : ℤ} {w : ℕ} {q : ℚ} (ht : fx17Close z d w = true)
    (he : |(q:ℝ) - (z:ℝ)/d| ≤ 1/10^60) : Rat17Close q w := by
  have hs := (fx17_fraction ht).2
  have hu := (abs_sub_le (q:ℝ) ((z:ℝ)/d) (dot17Factor w)).trans (add_le_add he hs)
  unfold Rat17Close
  apply (Rat.cast_le (K := ℝ)).mp
  push_cast
  unfold dot17Factor at hu
  exact hu.trans (by norm_num)

theorem fx17_c : (fx17C:ℝ)/(10^60) = rat17Const := by
  unfold fx17C rat17Const
  push_cast
  rfl

theorem fx17_d_pos : 0 < (fx17D:ℝ) := by unfold fx17D; positivity
theorem fx17_e_pos : 0 < (fx17E:ℝ) := by unfold fx17E fx17Scale; positivity

theorem fx17_f_raw (u : ℕ) :
    (fx17N u:ℝ)/fx17E = rat17Const * (((u:ℝ)-fx17Bias)/fx17Scale) := by
  rw [←fx17_c,fx17N,fx17E]
  push_cast
  rw [div_mul_div_comm]
  ring

theorem fx17_p_raw (x : ℤ) (v : ℕ) :
    (fx17P x v:ℝ)/fx17Z =
      1/2 + ((x:ℝ)/fx17D)*((fx17N v:ℝ)/fx17E) := by
  have hd := fx17_d_pos
  have he := fx17_e_pos
  unfold fx17P fx17Z
  push_cast
  field_simp
  ring

end Selection
