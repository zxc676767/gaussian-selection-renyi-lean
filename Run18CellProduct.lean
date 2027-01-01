import Run18CellNodes

/-! The normalized product attains its maximum at a half step.
Pair reflected knots and use the exponential tangent inequality. -/
noncomputable section
open Real Metric Finset
namespace Selection

theorem cell18_pair {i : ℕ} (hi : i ∈ circle12Idx.erase 11)
    {u : ℝ} (hu : |u| ≤ 1/2) :
    ‖(u:ℂ)-circle12Pt i‖ * ‖(u:ℂ)-circle12Pt (22-i)‖ = cell18M i + (1/4-u^2) := by
  obtain ⟨hne,hi⟩ := mem_erase.mp hi
  rw [circle12Idx,mem_range] at hi
  have e : circle12Pt (22-i) = -circle12Pt i := by
    rw [circle12Pt,circle12Pt,Nat.cast_sub (by omega : i ≤ 22)]
    push_cast
    ring
  have e' : circle12Pt i = ((i:ℝ)-11:ℝ) := by simp [circle12Pt]
  have hle : (1:ℝ) ≤ (circle12Abs i 11:ℝ) := by
    exact_mod_cast (show 1 ≤ circle12Abs i 11 by unfold circle12Abs;omega)
  have hval : |(i:ℝ)-11| = (circle12Abs i 11:ℝ) := by
    have h := circle12_norm i
    rwa [e',Complex.norm_real,Real.norm_eq_abs] at h
  have hu' : u^2 ≤ ((i:ℝ)-11)^2 := by
    rw [←sq_abs u,←sq_abs ((i:ℝ)-11)]
    exact pow_le_pow_left₀ (abs_nonneg _) (hu.trans ((show (1:ℝ)/2 ≤ 1 by norm_num).trans
      (hle.trans_eq hval.symm))) 2
  rw [e,sub_neg_eq_add,←norm_mul,mul_comm,←sq_sub_sq,e',← Complex.ofReal_pow,← Complex.ofReal_pow,
    ← Complex.ofReal_sub,Complex.norm_real,Real.norm_eq_abs,
    abs_of_nonpos (sub_nonpos.mpr hu'),neg_sub]
  unfold cell18M circle12Rad
  rw [←hval,sq_abs]
  ring

theorem cell18_tangent {z : ℝ} (hz : 0 ≤ z) :
    (∏ i ∈ cell18Side, (cell18M i + z)) ≤
    (0.651*1593350922240000)^2 * exp (4*z) := by
  calc
    _ ≤ ∏ i ∈ cell18Side, cell18M i * exp (z*(1/cell18M i)) := by
      refine prod_le_prod (fun i hi => add_nonneg (cell18_cast hi).2.le hz) (fun i hi => ?_)
      have hp := (cell18_cast hi).2
      have hh : cell18M i+z = cell18M i*(z*(1/cell18M i)+1) := by field_simp;ring
      exact hh.le.trans (mul_le_mul_of_nonneg_left (add_one_le_exp _) hp.le)
    _ ≤ _ := by
      rw [prod_mul_distrib,← Real.exp_sum,← mul_sum]
      exact mul_le_mul cell18_at_half (exp_le_exp.mpr (by
        linarith only [mul_le_mul_of_nonneg_left cell18_sum hz])) (exp_pos _).le (sq_nonneg _)

theorem cell18_edge (u : ℝ) : |u| * exp (2*(1/4-u^2)) ≤ 1/2 := by
  have hh : 2*|u| ≤ exp (2*|u|-1) := by linarith only [add_one_le_exp (2*|u|-1)]
  have he : 2*|u|-1+2*(1/4-u^2) ≤ 0 := by
    linarith only [sq_nonneg (2*|u|-1),sq_abs u]
  have hp := mul_le_mul_of_nonneg_right hh (exp_pos (2*(1/4-u^2))).le
  rw [←exp_add] at hp
  linarith only [hp,exp_le_exp.mpr he,exp_zero]

theorem cell18_product {u : ℝ} (hu : |u| ≤ 1/2) :
    ‖∏ a ∈ circle12Grid, ((u:ℂ)-a)‖ ≤ (0.651/2) * 1593350922240000 := by
  let g := fun i => ‖(u:ℂ)-circle12Pt i‖
  let S := circle12Idx.erase 11
  have hs (i : ℕ) (hi : i ∈ S) : 22-i ∈ S ∧ 22-(22-i)=i := by
    simp only [S,mem_erase,circle12Idx,mem_range] at hi ⊢
    omega
  have hr : (∏ i ∈ S, g (22-i)) = ∏ i ∈ S, g i :=
    prod_bij' (fun i _ => 22-i) (fun i _ => 22-i) (fun i h => (hs i h).1)
      (fun i h => (hs i h).1) (fun i h => (hs i h).2) (fun i h => (hs i h).2)
      (fun _ _ => rfl)
  let z := 1/4-u^2
  have hz : 0 ≤ z := by
    unfold z
    linarith only [pow_le_pow_left₀ (abs_nonneg u) hu 2,sq_abs u]
  have hh : (∏ i ∈ S, g i)^2 = ∏ i ∈ cell18Side, (cell18M i+z) := by
    calc
      _ = (∏ i ∈ S, g i) * ∏ i ∈ S, g (22-i) := by rw [hr,sq]
      _ = _ := by
        rw [←prod_mul_distrib]
        exact prod_congr rfl fun _ hi => cell18_pair hi hu
  have ht : (∏ i ∈ S, g i) ≤ 0.651*1593350922240000*exp (2*z) := by
    apply le_of_sq_le_sq _ (by positivity)
    rw [hh,mul_pow,sq (exp _),←exp_add,show 2*z+2*z=4*z by ring]
    exact cell18_tangent hz
  rw [circle12Grid,prod_image circle12_inj.injOn,norm_prod,
    ← mul_prod_erase _ _ (by decide : 11 ∈ circle12Idx),
    circle12_center,sub_zero,Complex.norm_real,Real.norm_eq_abs]
  apply le_trans (mul_le_mul_of_nonneg_left ht (abs_nonneg _))
  have hm : |u| * exp (2*z) ≤ 1/2 := cell18_edge u
  linarith only [hm]

end Selection
