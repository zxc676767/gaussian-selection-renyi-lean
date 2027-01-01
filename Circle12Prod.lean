import Circle12Index

noncomputable section
open Metric Finset
namespace Selection

theorem circle12_pair {i : ℕ} (hi : i ∈ circle12Idx.erase 11)
    {u : ℝ} (hu : |u| ≤ 1/2) :
    ‖(u:ℂ)-circle12Pt i‖ * ‖(u:ℂ)-circle12Pt (22-i)‖ ≤ (circle12Abs i 11:ℝ)^2 := by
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
    abs_of_nonpos (sub_nonpos.mpr hu'),neg_sub,←hval,sq_abs]
  exact sub_le_self _ (sq_nonneg _)

theorem circle12_product {u : ℝ} (hu : |u| ≤ 1/2) :
    ‖∏ a ∈ circle12Grid, ((u:ℂ)-a)‖ ≤ |u| * 1593350922240000 := by
  let g := fun i => ‖(u:ℂ)-circle12Pt i‖
  let S := circle12Idx.erase 11
  have hs (i : ℕ) (hi : i ∈ S) : 22-i ∈ S ∧ 22-(22-i)=i := by
    simp only [S,mem_erase,circle12Idx,mem_range] at hi ⊢
    omega
  have hr : (∏ i ∈ S, g (22-i)) = ∏ i ∈ S, g i :=
    prod_bij' (fun i _ => 22-i) (fun i _ => 22-i) (fun i h => (hs i h).1)
      (fun i h => (hs i h).1) (fun i h => (hs i h).2) (fun i h => (hs i h).2)
      (fun _ _ => rfl)
  have hh : (∏ i ∈ S, g i)^2 ≤ (∏ i ∈ S, (circle12Abs i 11:ℝ))^2 := by
    calc
      _ = (∏ i ∈ S, g i) * ∏ i ∈ S, g (22-i) := by rw [hr,sq]
      _ ≤ _ := by
        rw [← prod_mul_distrib,← prod_pow]
        exact prod_le_prod (fun _ _ => mul_nonneg (norm_nonneg _) (norm_nonneg _))
          (fun _ hi => circle12_pair hi hu)
  have ht : (∏ i ∈ S, g i) ≤ (1593350922240000:ℝ) := by
    have he : (∏ i ∈ S, (circle12Abs i 11:ℝ)) = 1593350922240000 := by
      rw [← Nat.cast_prod]
      exact_mod_cast circle12_den_zero
    rw [he] at hh
    exact le_of_sq_le_sq hh (by norm_num)
  rw [circle12Grid,prod_image circle12_inj.injOn,norm_prod,
    ← mul_prod_erase _ _ (by decide : 11 ∈ circle12Idx),
    circle12_center,sub_zero,Complex.norm_real,Real.norm_eq_abs]
  exact mul_le_mul_of_nonneg_left ht (abs_nonneg _)

end Selection
