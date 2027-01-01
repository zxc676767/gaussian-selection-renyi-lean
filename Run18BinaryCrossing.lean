import Run18BinaryLoss
import Run18BinaryChord

/-! Finite collections of shifted normal distribution functions.
A matching standard normal crosses the product only at the match. -/
noncomputable section
open Real Set Finset
namespace Selection

theorem bin18_decr : StrictAnti normalLoss := by
  apply strictAnti_of_deriv_neg
  intro x
  rw [(normalLoss_deriv x).deriv]
  exact neg_neg_of_pos (gaussianOmega_pos x)

variable {ι : Type*} [Fintype ι] {a : ι → ℝ} {z h : ℝ}

theorem bin18_sum (a : ι → ℝ) :
    -log (∏ i, gaussianPhi (a i)) = ∑ i, normalLoss (a i) := by
  unfold normalLoss
  rw [Real.log_prod Finset.univ (fun i => gaussianPhi (a i)) (fun i _ => (gaussianPhi_pos (a i)).ne'),sum_neg_distrib]

theorem bin18_product (a : ι → ℝ) [Nonempty ι] : (∏ i, gaussianPhi (a i)) ∈ Ioo (0:ℝ) 1 := by
  have hp : 0 < ∏ i, gaussianPhi (a i) := prod_pos fun _ _ => gaussianPhi_pos _
  have hl : 0 < -log (∏ i, gaussianPhi (a i)) := by
    rw [bin18_sum]
    exact sum_pos (fun _ _ => normalLoss_pos _) univ_nonempty
  exact ⟨hp,(log_neg_iff hp).mp (neg_pos.mp hl)⟩

theorem bin18_loss_eq (hs : gaussianPhi z = ∏ i, gaussianPhi (a i)) :
    normalLoss z = ∑ i, normalLoss (a i) := by
  rw [←bin18_sum,←hs,normalLoss]

variable [Nontrivial ι]

theorem bin18_below (hs : normalLoss z = ∑ i, normalLoss (a i)) (i : ι) : z < a i := by
  obtain ⟨j,hj⟩ := exists_ne i
  have h : normalLoss (a i) < ∑ k, normalLoss (a k) :=
    single_lt_sum (f := fun k => normalLoss (a k)) hj (mem_univ _) (mem_univ _)
      (normalLoss_pos _) (fun _ _ _ => (normalLoss_pos _).le)
  exact lt_of_not_ge fun hk => (h.trans_eq hs.symm).not_le (bin18_decr.antitone hk)

theorem bin18_hazard (hs : gaussianPhi z = ∏ i, gaussianPhi (a i)) :
    gaussianOmega z < ∑ i, gaussianOmega (a i) := by
  have ht := bin18_loss_eq hs
  have hh : StrictAnti (fun x => -gaussianOmega x / normalLoss x) := by
    intro x y h
    dsimp only
    rw [neg_div,neg_div]
    exact neg_lt_neg (bin18_rate h)
  have hr := bin18_dominate (f := fun x => -gaussianOmega x) hh (bin18_below ht) ht
  rw [sum_neg_distrib,neg_lt_neg_iff] at hr
  exact hr

theorem bin18_cross (hs : gaussianPhi z = ∏ i, gaussianPhi (a i)) (hh : 0 < h) :
    gaussianPhi (z+h) < ∏ i, gaussianPhi (a i+h) := by
  have ht := bin18_loss_eq hs
  have hr := bin18_left (bin18_below ht) ht hh
  rw [←bin18_sum (fun i => a i+h),normalLoss,neg_lt_neg_iff] at hr
  exact (log_lt_log_iff (gaussianPhi_pos _) (prod_pos (fun _ _ => gaussianPhi_pos _))).mp hr

end Selection
