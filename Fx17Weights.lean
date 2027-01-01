import Fx17Slope

noncomputable section
namespace Selection

theorem fx17_t (k i : ℕ) : fx17Arg (fx17T k i) = dot17T k i := by
  unfold fx17Arg fx17T dot17T quad17Point quad17Step quad17X fx17D quad17B
  push_cast
  ring

theorem fx17_quotient (b e d v f x p : ℝ) (hb : 0 < b) (he : 0 < e)
    (hd : 0 < d) (hp : 0 < p) :
    v*f*(x*p+2*d^2*f)/(b*e*d*p) =
      (v/b)*(f/e*(x/d+f/e/(p/(2*d*e)))) := by
  field_simp
  ring

theorem fx17_weight {k i w : ℕ} (hk : k < 28) (hi : i < 64)
    (h : fx17Weight k i w = true) : w ≤ 20*10^36 ∧ Rat17Close (rat17K k i) w := by
  simp only [fx17Weight,Bool.and_eq_true,decide_eq_true_eq] at h
  refine ⟨h.1.1,fx17_cert h.2 ?_⟩
  have ht := rat17_point hk hi
  rw [←fx17_t] at ht
  have hs := fx17_slope ht h.1.2.1 h.1.2.2
  have hp : 0 < (fx17P (fx17T k i) (fx17Calc 2 (fx17T k i)):ℝ) := by
    have hc := (fx17_ratio ht h.1.2.1 h.1.2.2).1
    have hz : 0 < (fx17Z:ℝ) := by
      unfold fx17Z
      push_cast
      exact mul_pos (mul_pos (by norm_num) fx17_d_pos) fx17_e_pos
    rw [fx17Phi,lt_div_iff₀ hz,zero_mul] at hc
    exact hc
  rw [rat17_cast_k,←fx17_t]
  simp only [Int.cast_mul,Int.cast_add,Int.cast_pow,Int.cast_natCast,Int.cast_ofNat]
  rw [fx17_quotient _ _ _ _ _ _ _ quad17_base fx17_e_pos fx17_d_pos hp]
  have he : (fx17Z:ℝ) = 2*(fx17D:ℝ)*fx17E := by unfold fx17Z; push_cast; rfl
  rw [←he]
  change |quad17W i*rat17D (fx17Arg (fx17T k i))-quad17W i*fx17Slope (fx17T k i)| ≤ _
  rw [←mul_sub,abs_mul]
  exact (mul_le_of_le_one_left (abs_nonneg _) (quad17_sites_real hi).2).trans
    (hs.trans (by norm_num))

def Fx17Weights (u : ℕ → List ℕ) : Prop := ∀ k < 28, fx17WRow k (u k) = true

theorem fx17_weights {u : ℕ → List ℕ} (h : Fx17Weights u) : Rat17Weights (fx17Read u) := by
  intro k hk i hi
  have hs := h k hk
  simp only [fx17WRow,fx17WBlock,List.all_eq_true,List.mem_range] at hs
  have hv := hs (i/8) (by omega) (i%8) (by omega)
  rw [Nat.div_add_mod] at hv
  exact fx17_weight hk hi hv

end Selection
