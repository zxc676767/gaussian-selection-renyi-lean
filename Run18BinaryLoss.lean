import NormalLogTail

/-! The strict single-crossing inequality for shifted maxima,
proved by comparing finite translates of the log loss. -/
noncomputable section
open Real Set
namespace Selection

theorem bin18_rate : StrictMono (fun x => gaussianOmega x / normalLoss x) := by
  apply strictMono_of_deriv_pos
  intro x
  rw [((gaussianOmega_deriv x).div (normalLoss_deriv x) (normalLoss_pos x).ne').deriv]
  apply div_pos _ (pow_pos (normalLoss_pos x) _)
  have hh := mul_lt_mul_of_pos_right (mills_loss_strict x) (gaussianOmega_pos x)
  unfold millsL at hh
  linarith only [hh]

theorem bin18_translate {h : ℝ} (hh : 0 < h) :
    StrictAnti (fun x => normalLoss (x+h) / normalLoss x) := by
  apply strictAnti_of_deriv_neg
  intro x
  have ht := (div_lt_div_iff₀ (normalLoss_pos x) (normalLoss_pos (x+h))).mp
    (bin18_rate (lt_add_of_pos_right x hh))
  have hd := (normalLoss_deriv (x+h)).comp x ((hasDerivAt_id' x).add_const h)
  change HasDerivAt (fun t => normalLoss (t+h)) _ x at hd
  rw [(hd.div (normalLoss_deriv x) (normalLoss_pos x).ne').deriv]
  apply div_neg_of_neg_of_pos _ (pow_pos (normalLoss_pos x) _)
  linarith only [ht]

variable {ι : Type*} [Fintype ι] [Nonempty ι] {a : ι → ℝ} {z h : ℝ}

theorem bin18_dominate {f : ℝ → ℝ} (hf : StrictAnti (fun x => f x / normalLoss x))
    (ha : ∀ i, z < a i) (hs : normalLoss z = ∑ i, normalLoss (a i)) :
    (∑ i, f (a i)) < f z := by
  calc
    _ < ∑ i, (f z/normalLoss z) * normalLoss (a i) := by
      apply Finset.sum_lt_sum_of_nonempty Finset.univ_nonempty
      intro i _
      exact (div_lt_iff₀ (normalLoss_pos (a i))).mp (hf (ha i))
    _ = f z := by rw [←Finset.mul_sum,←hs,div_mul_cancel₀ _ (normalLoss_pos z).ne']

theorem bin18_left (ha : ∀ i, z < a i) (hs : normalLoss z = ∑ i, normalLoss (a i))
    (hh : 0 < h) : (∑ i, normalLoss (a i+h)) < normalLoss (z+h) :=
  bin18_dominate (f := fun x => normalLoss (x+h)) (bin18_translate hh) ha hs

end Selection
