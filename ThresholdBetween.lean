import GaussianCurvature
import SharpLarge

noncomputable section
open Real Selection Set
namespace SharpGap
variable {n : ℕ} {p : Fin n → ℝ}

def secRate (J : ℝ → ℝ) (a b : ℝ) :=
  if b = a then deriv J b / J b else log (J a / J b)/(a-b)

theorem secRate_bounds (hp : Law p) (v : Fin n → ℝ) {a b : ℝ} (h : b ≤ a) :
    let J := gaussianJ p v
    deriv J b / J b ≤ secRate J a b + (a-b)/2 ∧
      secRate J a b ≤ deriv J a / J a + (a-b)/2 := by
  dsimp only
  rcases h.eq_or_lt with e|e
  · subst a; simp [secRate]
  let J := gaussianJ p v
  let F := fun x => log (J x)+x^2/2
  let G := fun x => deriv J x / J x + x
  have hd (x : ℝ) : HasDerivAt F (G x) x := by
    convert (((gaussianJ_differentiable hp v x).hasDerivAt.log (gaussianJ_pos hp v x).ne').add
      (((hasDerivAt_id' x).pow 2).div_const 2)) using 1
    unfold G J
    ring
  have hm : StrictMono G := by
    intro x y hxy
    simpa only [G,J,gaussianM,neg_neg,sub_neg_eq_add] using
      gaussianM_difference hp v (neg_lt_neg hxy)
  obtain ⟨z,⟨h1,h2⟩,hz⟩ := exists_hasDerivAt_eq_slope F G e
    (fun x _ => (hd x).continuousAt.continuousWithinAt) (fun x _ => hd x)
  have hlo := (lt_div_iff₀ (sub_pos.mpr e)).mp ((hm h1).trans_eq hz)
  have hhi := (div_lt_iff₀ (sub_pos.mpr e)).mp (hz.symm.trans_lt (hm h2))
  unfold G F J at hlo hhi
  rw [secRate,if_neg e.ne,log_div (gaussianJ_pos hp v _).ne' (gaussianJ_pos hp v _).ne']
  constructor
  · rw [← sub_le_iff_le_add,le_div_iff₀ (sub_pos.mpr e)]
    linarith
  rw [div_le_iff₀ (sub_pos.mpr e)]
  linarith

theorem secRate_transfer (hp : Law p) (v : Fin n → ℝ) {a b c : ℝ}
    (hab : b ≤ a) (hbc : c ≤ b) :
    secRate (gaussianJ p v) b c ≤ secRate (gaussianJ p v) a b + (a-b)/2 + (b-c)/2 := by
  have h := (secRate_bounds hp v hab).1
  exact (secRate_bounds hp v hbc).2.trans (add_le_add_right h _)

end SharpGap
