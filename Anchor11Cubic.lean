import Inter11Ratio
import ChordRatio

/-! Cubic majorant on the full residual chord interval. -/
noncomputable section
open Real Set Filter
open scoped Topology
namespace Selection

open Profiles

theorem anchor11_exp_neg {z : ℝ} (hz : 0 ≤ z) : exp (-z) ≤ 1-z+z^2/2 := by
  apply sub_nonneg.mp
  refine chordNonneg (f := fun t => 1-t+t^2/2-exp (-t)) (by norm_num) ?_ hz
  intro t _
  refine ⟨t-1+exp (-t), ?_, by linarith [add_one_le_exp (-t)]⟩
  have h := hasDerivAt_id' t
  convert (((h.const_sub 1).add ((h.pow 2).div_const 2)).sub h.neg.exp) using 1
  ring

theorem anchor11_exp9 : exp (9/4) < 19/2 := by
  have h : exp (9/4)^4 < (19/2:ℝ)^4 := by
    rw [←exp_nat_mul, show (↑(4:ℕ):ℝ)*(9/4) = (↑(9:ℕ):ℝ)*1 by norm_num, exp_nat_mul]
    exact lt_of_le_of_lt (pow_le_pow_left₀ (exp_pos 1).le exp_one_lt_d9.le 9) (by norm_num)
  by_contra! hn
  exact h.not_le (pow_le_pow_left₀ (by norm_num) hn 4)

theorem anchor11_exp_pos {z : ℝ} (hz : 0 ≤ z) (hu : z ≤ 9/4) :
    exp z ≤ 1+z+z^2/2+z^3/3 := by
  let f : ℝ → ℝ := fun t => (1+t+t^2/2+t^3/3)*exp (-t)
  have hd (t : ℝ) : HasDerivAt f (t^2*(1/2-t/3)*exp (-t)) t := by
    have h := hasDerivAt_id' t
    convert ((((h.const_add 1).add ((h.pow 2).div_const 2)).add
      ((h.pow 3).div_const 3)).mul h.neg.exp) using 1
    ring
  have hh : 1 ≤ f z := by
    rcases le_total z (3/2) with hl|hl
    · have hu' : MonotoneOn f (Icc 0 (3/2)) := by
        apply monotoneOn_of_deriv_nonneg (convex_Icc _ _)
          (fun t _ => (hd t).continuousAt.continuousWithinAt)
          (fun t _ => (hd t).differentiableAt.differentiableWithinAt)
        intro t ht
        have hh := (interior_subset ht : t ∈ Icc (0:ℝ) (3/2)).2
        rw [(hd t).deriv]
        exact mul_nonneg (mul_nonneg (sq_nonneg t) (by linarith)) (exp_pos _).le
      exact (show 1 = f 0 by norm_num [f]).trans_le (hu' ⟨le_rfl,by norm_num⟩ ⟨hz,hl⟩ hz)
    have hd' : AntitoneOn f (Icc (3/2) (9/4)) := by
      apply antitoneOn_of_deriv_nonpos (convex_Icc _ _)
        (fun t _ => (hd t).continuousAt.continuousWithinAt)
        (fun t _ => (hd t).differentiableAt.differentiableWithinAt)
      intro t ht
      have hh := (interior_subset ht : t ∈ Icc (3/2:ℝ) (9/4)).1
      rw [(hd t).deriv]
      exact mul_nonpos_of_nonpos_of_nonneg
        (mul_nonpos_of_nonneg_of_nonpos (sq_nonneg t) (by linarith)) (exp_pos _).le
    refine le_trans ?_ (hd' ⟨hl,hu⟩ ⟨by norm_num,le_rfl⟩ hu)
    dsimp [f]
    rw [exp_neg,←div_eq_mul_inv,le_div_iff₀ (exp_pos _)]
    linarith [anchor11_exp9]
  dsimp [f] at hh
  rwa [exp_neg,←div_eq_mul_inv,le_div_iff₀ (exp_pos _),one_mul] at hh

theorem anchor11_cosh {z : ℝ} (hz : 0 ≤ z) (hu : z ≤ 9/4) :
    exp z*(1-exp (-z))^2 ≤ z^2*(1+z/3) := by
  have he : exp z*(1-exp (-z))^2 = exp z + exp (-z) - 2 := by
    rw [exp_neg]
    field_simp
    ring
  rw [he]
  linarith [anchor11_exp_neg hz,anchor11_exp_pos hz hu]

end Selection
