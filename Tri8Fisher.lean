import FisherHull
import ThresholdSecant

/-! A two-sided quadratic bound on a finite score chord. On a
three-label hull, the correction coefficient is 1/3. -/
noncomputable section
open Real SharpGap Set
namespace Selection
variable {n : ℕ} {p v : Fin n → ℝ} {i j k : Fin n} {a b c K : ℝ}

theorem tri8_score_bound (hp : Law p) (hab : b ≤ a)
    (hk : ∀ t ∈ Icc b a, deriv (gaussianM p v) (-t) ≤ 2*K) :
    let J := gaussianJ p v
    deriv J b / J b ≤ secRate J a b + K*(a-b) ∧
      secRate J a b ≤ deriv J a / J a + K*(a-b) := by
  dsimp only
  rcases hab.eq_or_lt with e|e
  · subst a; simp [secRate]
  let J := gaussianJ p v
  let F := fun x => log (J x)+K*x^2
  let G := fun x => deriv J x / J x + 2*K*x
  have hd (x : ℝ) : HasDerivAt F (G x) x := by
    convert (((gaussianJ_differentiable hp v x).hasDerivAt.log (gaussianJ_pos hp v x).ne').add
      (((hasDerivAt_id' x).pow 2).const_mul K)) using 1
    unfold G J
    ring
  have hd' (x : ℝ) : HasDerivAt G (-deriv (gaussianM p v) (-x) + 2*K) x := by
    have he : G = fun z => gaussianM p v (-z) + 2*K*z := by
      funext t
      simp only [G,J,gaussianM,neg_neg]
    rw [he]
    simpa only [Function.comp_def,mul_neg,mul_one] using
      ((((gaussianM_smooth hp v).1 (-x)).hasDerivAt.comp x (hasDerivAt_id' x).neg).add
        ((hasDerivAt_id' x).const_mul (2*K)))
  have hm : MonotoneOn G (Icc b a) := by
    apply monotoneOn_of_deriv_nonneg (convex_Icc _ _)
      (fun t _ => (hd' t).continuousAt.continuousWithinAt)
      (fun t _ => (hd' t).differentiableAt.differentiableWithinAt)
    intro t ht
    rw [(hd' t).deriv]
    linarith only [hk t (interior_subset ht)]
  obtain ⟨z,hz,he⟩ := exists_hasDerivAt_eq_slope F G e
    (fun x _ => (hd x).continuousAt.continuousWithinAt) (fun x _ => hd x)
  have hz' := Ioo_subset_Icc_self hz
  have hlo := (le_div_iff₀ (sub_pos.mpr e)).mp ((hm (left_mem_Icc.mpr e.le) hz' hz.1.le).trans_eq he)
  have hhi := (div_le_iff₀ (sub_pos.mpr e)).mp (he.symm.trans_le
    (hm hz' (right_mem_Icc.mpr e.le) hz.2.le))
  unfold G F J at hlo hhi
  rw [secRate,if_neg e.ne,log_div (gaussianJ_pos hp v _).ne' (gaussianJ_pos hp v _).ne']
  constructor
  · rw [← sub_le_iff_le_add,le_div_iff₀ (sub_pos.mpr e)]
    linarith only [hlo]
  rw [div_le_iff₀ (sub_pos.mpr e)]
  linarith only [hhi]

theorem tri8_score_transfer (hp : Law p) (hn : (positiveSupport p).card = 3)
    (hk : 0 < p k) (hck : v k ≤ c) (hab : b ≤ a) (hbc : c ≤ b) :
    secRate (gaussianJ p v) b c ≤ secRate (gaussianJ p v) a b + (a-c)/3 := by
  have hd (t : ℝ) (ht : c ≤ t) : deriv (gaussianM p v) (-t) ≤ 2*(1/3) := by
    have h := (gaussianM_fisher hp (by omega) hk (hck.trans ht)).2
    rw [hn] at h
    norm_num at h
    linarith only [h]
  have h1 := (tri8_score_bound hp hab (fun t ht => hd t (hbc.trans ht.1))).1
  have h2 := (tri8_score_bound hp hbc (fun t ht => hd t ht.1)).2
  linarith only [h1,h2]

end Selection
