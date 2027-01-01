import Quad17Rule
import Quad17Data

noncomputable section
namespace Selection

def quad17X (i : ℕ) : ℝ := (quad17U i:ℝ)/quad17B
def quad17W (i : ℕ) : ℝ := (quad17V i:ℝ)/quad17B

theorem quad17_base : 0 < (quad17B:ℝ) := by norm_num [quad17B]

theorem quad17_sites_real {i : ℕ} (hi : i < 64) :
    |quad17X i| ≤ 1/2 ∧ |quad17W i| ≤ 1 := by
  have hs := quad17_sites i hi
  simp only [quad17SiteCheck,decide_eq_true_eq,Int.natCast_natAbs] at hs
  have hu : |(quad17U i:ℝ)| * 2 ≤ (quad17B:ℝ) := by exact_mod_cast hs.1
  have hv : |(quad17V i:ℝ)| ≤ (quad17B:ℝ) := by exact_mod_cast hs.2
  rw [quad17X,quad17W,abs_div,abs_div,abs_of_pos quad17_base,div_le_div_iff₀
    quad17_base (by norm_num),div_le_iff₀ quad17_base,one_mul]
  exact ⟨hu,hv⟩

theorem quad17_acc (n k : ℕ) :
    (∑ i ∈ Finset.range k, quad17W i * quad17X i ^ n) =
      (quad17Acc n k:ℝ)/quad17D n := by
  induction k with
  | zero => simp [quad17Acc]
  | succ k ih =>
    rw [Finset.sum_range_succ,ih,quad17Acc,Int.cast_add,add_div,quad17X,quad17W,
      div_pow,div_mul_div_comm,Int.cast_mul,Int.cast_pow,quad17D,Int.cast_pow,pow_succ']

theorem quad17_moment_eq (n : ℕ) :
    quad17Moment n = (quad17N n:ℝ)/quad17H n := by
  unfold quad17Moment quad17N quad17H
  push_cast
  rw [←neg_div,div_pow,div_pow,one_pow,←sub_div,div_div]

theorem quad17_error_real (n : ℕ) (hn : n < 128) :
    |quad17Moment n - quad17Sum quad17X quad17W (fun u => u^n)| ≤ 1/10^40 := by
  have hs := quad17_moments n hn
  simp only [quad17MomentCheck,decide_eq_true_eq,Int.natCast_natAbs] at hs
  have he : |(quad17Residual n:ℝ)| * 10^40 ≤ (quad17H n:ℝ)*quad17D n := by
    exact_mod_cast hs
  have hh : 0 < (quad17H n:ℝ) := by unfold quad17H; push_cast; positivity
  have hd : 0 < (quad17D n:ℝ) := by
    rw [quad17D,Int.cast_pow]; exact pow_pos quad17_base _
  rw [quad17_moment_eq,quad17Sum,quad17_acc,div_sub_div _ _ hh.ne' hd.ne',
    abs_div,abs_of_pos (mul_pos hh hd),div_le_div_iff₀ (mul_pos hh hd) (by norm_num),one_mul]
  rw [quad17Residual,Int.cast_sub,Int.cast_mul,Int.cast_mul] at he
  simpa only [mul_comm] using he

/-- All 128 absolute moment conditions follow from exact integer
comparisons in the kernel. No library of quadrature constants is assumed. -/
theorem quad17_exact : Quad17Rule quad17X quad17W :=
  ⟨fun _ h => (quad17_sites_real h).1,fun _ h => (quad17_sites_real h).2,quad17_error_real⟩

end Selection
