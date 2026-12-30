import ThresholdBetween

noncomputable section
open Real
namespace SharpGap

def divided (Y : ℝ → ℝ) (a b : ℝ) :=
  if b = a then deriv Y b else (Y a - Y b) / (a-b)

variable {J : ℝ → ℝ}

theorem score_deriv_rewrite (hJ : Differentiable ℝ J) (hp : ∀ x, 0 < J x) (β x : ℝ) :
    deriv (fun y => J y ^ β) x = J x ^ β * (β * (deriv J x / J x)) := by
  rw [((hJ x).hasDerivAt.rpow_const (p := β) (Or.inl (hp x).ne')).deriv]
  have he : J x ^ β = J x ^ (β-1) * J x := by
    rw [← rpow_add_one (hp x).ne',sub_add_cancel]
  rw [he]
  field_simp [(hp x).ne']
  ring

theorem exp_secRate (hp : ∀ x, 0 < J x) {a b : ℝ} (hab : b < a) (β : ℝ) :
    exp ((a-b)*(β*secRate J a b)) = J a ^ β / J b ^ β := by
  have hne := (sub_pos.mpr hab).ne'
  rw [secRate,if_neg hab.ne,mul_left_comm, mul_div_cancel₀ _ hne,
    ← div_rpow (hp a).le (hp b).le, rpow_def_of_pos (div_pos (hp a) (hp b)),mul_comm β]

theorem rise_divided (hJ : Differentiable ℝ J) (hp : ∀ x, 0 < J x)
    {a b : ℝ} (hab : b ≤ a) (β : ℝ) :
    divided (fun y => J y ^ β) a b = J b ^ β * rise (a-b) (β * secRate J a b) := by
  rcases hab.eq_or_lt with e|e
  · subst a
    simpa only [divided,secRate,sub_self,rise,if_true] using score_deriv_rewrite hJ hp β b
  rw [divided,if_neg e.ne,rise,if_neg (sub_pos.mpr e).ne',exp_secRate hp e β, ← mul_div_assoc,
    mul_sub,mul_one,mul_div_cancel₀ _ (rpow_pos_of_pos (hp b) β).ne']

theorem fall_divided (hJ : Differentiable ℝ J) (hp : ∀ x, 0 < J x)
    {a b : ℝ} (hab : b ≤ a) (β : ℝ) :
    divided (fun y => J y ^ β) a b = J a ^ β * fall (a-b) (β * secRate J a b) := by
  rcases hab.eq_or_lt with e|e
  · subst a
    simpa only [divided,secRate,sub_self,fall,if_true] using score_deriv_rewrite hJ hp β b
  rw [divided,if_neg e.ne,fall,if_neg (sub_pos.mpr e).ne',exp_neg,exp_secRate hp e β,
    inv_div, ← mul_div_assoc,mul_sub,mul_one,mul_div_cancel₀ _ (rpow_pos_of_pos (hp a) β).ne']

end SharpGap
